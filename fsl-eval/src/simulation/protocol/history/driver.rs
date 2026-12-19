// SPDX-License-Identifier: AGPL-3.0-or-later
//! Joint fixed-observation histories, independent of verdict reachability.

use ix_trace_rs::implements;

use std::collections::VecDeque;

use filament_checked::model::protocol::ProtocolNodeId;
use fsl_foundation::budget::DiagnosticBudget;

use super::admission::ProjectionStop;
use super::bindings::{Binding, Bindings};
use super::control::{Action, Control, ControlStop};
use super::producer::{ProducerIndex, Producers};
use super::queue::Queues;
use super::witness;
use crate::simulation::model::{CandidateCount, ModelKeyError};
use crate::simulation::protocol::identity::ThreadPath;
use crate::simulation::protocol::ProtocolRefusal;
use fsl_foundation::diagnostic::EncodingRefusal;

#[cfg(test)]
pub(super) mod probe;
mod recurrence;

#[derive(Default)]
struct Frontier {
    entries: VecDeque<Entry>,
    expanding: Option<usize>,
}

struct Entry {
    configuration: Configuration,
    source: Option<usize>,
    kind: EntryKind,
}

#[derive(Clone, Copy, PartialEq)]
enum EntryKind {
    Ordinary,
    Probe,
    FinalProbe,
}

/// Private allocation indices never replace native runtime ordinals.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(super) struct ThreadIndex(pub(super) usize);
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(super) struct ParallelIndex(pub(super) usize);

pub(super) struct Thread {
    pub(super) path: ThreadPath,
    pub(super) start: ProducerIndex,
    pub(super) over: ProducerIndex,
    pub(super) trigger: Option<Binding>,
    pub(super) captures: Vec<Binding>,
    pub(super) bindings: Bindings,
    pub(super) control: Control,
    pub(super) status: Status,
    pub(super) parent: Option<ParallelIndex>,
    pub(super) alive: bool,
    pub(super) branch: Option<usize>,
}

#[derive(Clone, Copy)]
pub(super) enum Status {
    Running,
    Waiting(ParallelIndex),
    Complete,
    Cancelled,
}

/// One actual native fork invocation. Native ordinal reuse is independent
/// of this private evidence index and of completed fork witnesses.
pub(super) struct Parallel {
    pub(super) parent: ThreadIndex,
    pub(super) node: ProtocolNodeId,
    pub(super) ordinal: u64,
    pub(super) children: Vec<ThreadIndex>,
    pub(super) joined: bool,
    pub(super) alive: bool,
}

pub(super) struct Configuration {
    pub(super) threads: Vec<Thread>,
    pub(super) parallels: Vec<Parallel>,
    pub(super) queues: Queues,
    pub(super) lifecycle: super::lifecycle::Instances,
    pub(super) trace: Vec<Trace>,
    pub(super) summary: super::summary::Summary,
    pub(super) sends: super::send_history::SendHistory,
    /// Private queue-only context; every actual protocol extension clears it.
    pub(super) queue_context: Option<usize>,
}

/// The actual driver retains footprints and effective-effect facts rather
/// than projecting to endpoint identities before compatibility is known.
pub(super) enum Trace {
    Produced {
        thread: ThreadIndex,
        node: ProtocolNodeId,
        producer: Option<ProducerIndex>,
        effect: super::native::Effect,
        actor: Option<super::roles::Actor>,
    },
    Rejected {
        thread: ThreadIndex,
        node: ProtocolNodeId,
    },
    Activation {
        thread: ThreadIndex,
    },
    Role {
        thread: ThreadIndex,
        role: usize,
        object: super::lifecycle::RoleObjectIndex,
        kind: crate::simulation::protocol::identity::StepKind,
    },
    Compensation {
        thread: ThreadIndex,
        registration: crate::simulation::protocol::Registered,
        actor: Option<super::roles::Actor>,
        record: Option<ProducerIndex>,
        kind: crate::simulation::protocol::identity::StepKind,
        effect: Option<super::native::Effect>,
    },
    Fork {
        parent: ThreadIndex,
        parallel: ParallelIndex,
    },
    Join {
        parent: ThreadIndex,
        parallel: ParallelIndex,
    },
}

pub(super) enum Stop {
    Projection(ProjectionStop),
    Control(ControlStop),
    Native(Box<super::native::Stop>),
    Invariant(ProtocolRefusal),
    Witness(witness::WitnessStop),
    Queue(super::queue::QueueStop),
}
impl core::fmt::Debug for Stop {
    fn fmt(&self, formatter: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        match self {
            Self::Projection(original) => {
                formatter.debug_tuple("Projection").field(original).finish()
            }
            Self::Control(original) => formatter.debug_tuple("Control").field(original).finish(),
            Self::Native(original) => formatter.debug_tuple("Native").field(original).finish(),
            Self::Invariant(original) => {
                formatter.debug_tuple("Invariant").field(original).finish()
            }
            Self::Witness(_) => formatter.write_str("Witness"),
            Self::Queue(_) => formatter.write_str("Queue"),
        }
    }
}
impl Stop {
    pub(super) fn native(original: super::native::Stop) -> Self {
        Self::Native(Box::new(original))
    }
}
impl From<ProjectionStop> for Stop {
    fn from(v: ProjectionStop) -> Self {
        Self::Projection(v)
    }
}
impl From<ControlStop> for Stop {
    fn from(v: ControlStop) -> Self {
        Self::Control(v)
    }
}
impl From<super::native::Stop> for Stop {
    fn from(v: super::native::Stop) -> Self {
        Self::Native(Box::new(v))
    }
}

impl From<ProtocolRefusal> for Stop {
    fn from(stop: ProtocolRefusal) -> Self {
        Self::Invariant(stop)
    }
}

impl From<super::queue::QueueStop> for Stop {
    fn from(stop: super::queue::QueueStop) -> Self {
        Self::Queue(stop)
    }
}

/// Native alternatives keep admitted values distinct from exhaustive empty
/// production and temporary blocking. Only a genuine lazy expression read can
/// report an unvisited producer; absence of a queued payload is not that read.
pub(super) enum Produced {
    Alternatives(Vec<Production>),
    Rejected,
    Deferred,
}

/// The native adapter returns Rejected only after all relevant alternatives
/// completed. A refusal, unavailable frame, undefined value or denied charge
/// returns Err and can never be mistaken for an exhaustively empty producer.
pub(super) struct Production {
    pub(super) actor: Option<super::roles::Actor>,
    pub(super) producer: Option<ProducerIndex>,
    pub(super) effect: super::native::Effect,
    pub(super) queue: QueueUpdate,
    pub(super) progress: Progress,
}

impl Production {
    #[implements("FR-226-AC-11", "FR-226-AC-13")]
    pub(super) fn copy(&self, owner: &DiagnosticBudget) -> Result<Self, ProjectionStop> {
        work(owner, 1)?;
        Ok(Self {
            actor: self.actor,
            producer: self.producer,
            effect: self.effect.copy(owner)?,
            queue: match &self.queue {
                QueueUpdate::None => QueueUpdate::None,
                QueueUpdate::Change(change) => QueueUpdate::Change(change.copy(owner)?),
                QueueUpdate::State(queues) => QueueUpdate::State(queues.copy(owner)?),
            },
            progress: self.progress,
        })
    }
}

pub(super) enum QueueUpdate {
    None,
    Change(super::queue::Change),
    State(Queues),
}

/// A blocked interval may have admitted some real deliveries without binding
/// the send or leaving its native control. Its frozen product is in Queues.
#[derive(Clone, Copy)]
pub(super) enum Progress {
    Complete,
    Message { node: ProtocolNodeId, ordinal: u64 },
    Resume,
}

#[derive(Clone, Copy)]
enum After {
    Node(ProtocolNodeId),
    Enter(ProtocolNodeId),
}

/// A denied extension retains the already validated prefix by move. The
/// conversion into the admitted warning stream does not run this relation again.
pub(super) struct Completion {
    pub(super) warnings: Vec<super::native::Warning>,
    pub(super) stop: Option<Stop>,
}

type DeferredDependency<'table, 'authority> = (
    Stop,
    crate::value::PreparedDiagnosticSelection<'table, 'authority>,
);

struct Visited<'table, 'authority> {
    configuration: Configuration,
    dependency: Option<DeferredDependency<'table, 'authority>>,
}

/// Return only the actual earlier dependency selected by the existing native
/// closure reduction. Other actors may have executed since it was deferred.
#[implements("FR-226-AC-13", "FR-226-AC-16")]
fn return_dependency(
    (original, selection): DeferredDependency<'_, '_>,
    owner: &DiagnosticBudget,
) -> Result<(), Stop> {
    selection
        .restore(owner)
        .map_err(super::native::Stop::Frame)?;
    Err(original)
}

/// Only an actual lazy read establishes this obligation. Empty native queue
/// alternatives, blocked receives and completed false constraints never do.
fn dependency_unvisited(stop: &Stop) -> bool {
    matches!(
        stop,
        Stop::Native(native) if matches!(
            native.as_ref(),
            super::native::Stop::Evaluation(evaluation)
                if matches!(
                    evaluation.as_ref(),
                    fsl_foundation::diagnostic::DiagnosticEvaluation::Stopped {
                        cause: fsl_foundation::budget::DiagnosticStop::ContextUnavailable(
                            fsl_foundation::budget::DiagnosticContextUnavailable::DependencyUnvisited
                        ),
                        ..
                    }
                )
        )
    )
}

// Only a canonical return closes a recurrence. A local queue projection
// merely suppresses re-expansion; the actual successor still reaches here.
#[implements(
    "FR-226-AC-4",
    "FR-226-AC-12",
    "FR-226-AC-13",
    "FR-226-AC-14",
    "FR-226-AC-16"
)]
fn resolve(
    entry: &Entry,
    target: Option<usize>,
    graph: &mut recurrence::Graph,
    visited: &mut [Visited<'_, '_>],
    native: &super::native::Native<'_, '_, '_>,
    warnings: &mut Vec<super::native::Warning>,
    owner: &DiagnosticBudget,
) -> Result<(), Stop> {
    let cycle = match target {
        Some(target) => graph.revisit(entry.source, target, owner)?,
        None => false,
    };
    let Some(source) = entry.source else {
        // A repeated seed has no incoming transition.
        return Ok(());
    };
    let terminal = entry.kind == EntryKind::FinalProbe && graph.terminal(source, owner)?;
    #[cfg(test)]
    if entry.kind != EntryKind::Ordinary {
        probe::record(probe::Event::Probe {
            source,
            target,
            cycle,
            terminal,
        });
    }
    let debt = if terminal {
        native.finish_configuration(&visited[source].configuration, warnings, owner)?;
        visited[source].dependency.is_some().then_some(source)
    } else if cycle {
        // Canonical equality includes actual sharing and all alternative
        // transfers. A join with an as-yet unseen sibling writer does not.
        graph.finish_cycle(
            source,
            || native.finish_configuration(&entry.configuration, warnings, owner),
            |id| visited[id].dependency.is_some(),
            owner,
        )?
    } else {
        return Ok(());
    };
    #[cfg(test)]
    probe::record(probe::Event::Projected {
        visit: target.unwrap_or(source),
        debt,
    });
    if let Some(original) = debt.and_then(|id| visited[id].dependency.take()) {
        return return_dependency(original, owner);
    }
    Ok(())
}

#[implements(
    "FR-226-AC-4",
    "FR-226-AC-9",
    "FR-226-AC-11",
    "FR-226-AC-12",
    "FR-226-AC-13",
    "FR-226-AC-14",
    "FR-226-AC-16"
)]
pub(super) fn run_into<'program>(
    native: &super::native::Native<'_, 'program, '_>,
    initial: Vec<Configuration>,
    producers: &mut Producers<'_>,
    candidates: &mut CandidateCount,
    owner: &DiagnosticBudget,
    activation: &[super::start::Roots],
    warnings: &mut Vec<super::native::Warning>,
) -> Result<(), Stop> {
    let mut frontier = Frontier::default();
    let mut graph = recurrence::Graph::new(owner)?;
    let mut queue_contexts = Vec::<Vec<Queues>>::new();
    let mut visited = Vec::<Visited<'_, '_>>::new();
    for seed in initial {
        push(&mut frontier, seed, owner)?;
    }
    while let Some(mut entry) = frontier.entries.pop_front() {
        work(owner, 1)?;
        super::roles::normalize_scoped(native, &mut entry.configuration)?;
        let mut known = None;
        for (index, previous) in visited.iter().enumerate() {
            candidates
                .charge(&mut super::admission::diagnostic_context(owner))
                .map_err(super::native::Stop::Expansion)?;
            if super::key::equivalent(
                &previous.configuration,
                &entry.configuration,
                native,
                producers,
            )? {
                known = Some(index);
                break;
            }
        }
        if known.is_some() || entry.kind != EntryKind::Ordinary {
            resolve(
                &entry,
                known,
                &mut graph,
                &mut visited,
                native,
                warnings,
                owner,
            )?;
            continue;
        }
        let mut configuration = entry.configuration;
        let snapshot = configuration.copy(owner)?;
        super::witness::reserve_one(&mut visited, owner, 256 + 8)?;
        let visit_index = graph.discover(entry.source, owner)?;
        frontier.expanding = Some(visit_index);
        #[cfg(test)]
        probe::record(probe::Event::Visit { visit: visit_index });
        visited.push(Visited {
            configuration: snapshot,
            dependency: None,
        });
        let queue_context = match configuration.queue_context {
            Some(index) => index,
            None => {
                let mut queues = capacity(1, owner)?;
                let ready = configuration.queues.copy(owner)?;
                push_ready(&mut queues, ready, 256, owner)?;
                owner.retain(256).map_err(ProjectionStop::Owned)?;
                queue_contexts
                    .try_reserve_exact(1)
                    .map_err(|_| allocation::<Vec<Queues>>(queue_contexts.len() + 1))?;
                let index = queue_contexts.len();
                queue_contexts.push(queues);
                configuration.queue_context = Some(index);
                index
            }
        };
        let mut advanced = super::activation::extend(
            native,
            &configuration,
            activation,
            producers,
            candidates,
            |next| push(&mut frontier, next, owner).map_err(Stop::from),
        )?;
        advanced |= super::roles::extend(native, &configuration, producers, candidates, |next| {
            push(&mut frontier, next, owner).map_err(Stop::from)
        })?;
        let mut blocked_receives = Vec::new();
        let mut dependency = None;
        for index in 0..configuration.threads.len() {
            if !configuration.threads[index].alive {
                continue;
            }
            let thread = ThreadIndex(index);
            let before = frontier.entries.len();
            let result = (|| -> Result<bool, Stop> {
                match configuration.threads[index].status {
                    Status::Running => {
                        let mut current = configuration.copy(owner)?;
                        let action = current.threads[index]
                            .control
                            .next(native.program(), owner)?;
                        match action {
                            Action::Producer(node) => {
                                let alternatives = match native
                                    .produce(&current, thread, node, producers, candidates)?
                                {
                                    Produced::Deferred => {
                                        if native
                                            .program
                                            .messages
                                            .get(&node)
                                            .is_some_and(|message| message.from.is_some())
                                        {
                                            super::witness::reserve_one(
                                                &mut blocked_receives,
                                                owner,
                                                16,
                                            )?;
                                            blocked_receives.push((thread, node));
                                        }
                                        return Ok(false);
                                    }
                                    Produced::Rejected => {
                                        current.threads[index].bindings.bind(
                                            node,
                                            Binding::Rejected,
                                            owner,
                                        )?;
                                        current.threads[index].control.after_producer(node);
                                        current.record_send(native, thread, node, false, owner)?;
                                        append_trace(
                                            &mut current.trace,
                                            Trace::Rejected { thread, node },
                                            owner,
                                        )?;
                                        push(&mut frontier, current, owner)?;
                                        return Ok(true);
                                    }
                                    Produced::Alternatives(alternatives) => {
                                        if alternatives.is_empty() {
                                            return Err(Stop::Invariant(ProtocolRefusal::fault(
                                                "a-native-alternative-set-is-nonempty",
                                            )));
                                        }
                                        alternatives
                                    }
                                };
                                for production in alternatives {
                                    candidates
                                        .charge(&mut super::admission::diagnostic_context(owner))
                                        .map_err(super::native::Stop::Expansion)?;
                                    let mut next = current.copy(owner)?;
                                    install(
                                        native,
                                        producers,
                                        &mut next,
                                        thread,
                                        node,
                                        production,
                                        (After::Node(node), owner, candidates),
                                    )?;
                                    push(&mut frontier, next, owner)?;
                                }
                            }
                            Action::Fork(node) => {
                                native.fork(&mut current, thread, node, producers, candidates)?;
                                push(&mut frontier, current, owner)?;
                            }
                            Action::Choice(node) => {
                                let selected =
                                    native.choice(&current, thread, node, producers, candidates)?;
                                current.threads[index]
                                    .control
                                    .select_choice(&selected)
                                    .map_err(Stop::Invariant)?;
                                push(&mut frontier, current, owner)?;
                            }
                            Action::RepeatGuard(node) => {
                                let admitted = native
                                    .repeat_guard(&current, thread, node, producers, candidates)?;
                                current.threads[index].control.repeat_guard(
                                    node,
                                    admitted,
                                    native.program(),
                                    owner,
                                )?;
                                push(&mut frontier, current, owner)?;
                            }
                            Action::Check(node) => {
                                // Diagnostic endpoints remain structural. A genuine
                                // native false check does not invent a binder or
                                // turn this into the verdict's terminal prefix.
                                super::native::Native::check(
                                    native, &current, thread, node, producers, candidates,
                                )?;
                                current.threads[index].control.after_producer(node);
                                push(&mut frontier, current, owner)?;
                            }
                            Action::Await(node) => {
                                let awaited = native.program().awaited(node)?;
                                // Native timeout is independently enabled; it does
                                // not fabricate a matched event's record or effect.
                                candidates
                                    .charge(&mut super::admission::diagnostic_context(owner))
                                    .map_err(super::native::Stop::Expansion)?;
                                let mut timeout = current.copy(owner)?;
                                timeout.threads[index].control.enter(awaited.timeout);
                                push(&mut frontier, timeout, owner)?;
                                match native.produce(
                                    &current,
                                    thread,
                                    awaited.event,
                                    producers,
                                    candidates,
                                )? {
                                    Produced::Deferred | Produced::Rejected => {}
                                    Produced::Alternatives(alternatives) => {
                                        if alternatives.is_empty() {
                                            return Err(Stop::Invariant(ProtocolRefusal::fault(
                                                "a-native-alternative-set-is-nonempty",
                                            )));
                                        }
                                        for production in alternatives {
                                            candidates
                                                .charge(&mut super::admission::diagnostic_context(
                                                    owner,
                                                ))
                                                .map_err(super::native::Stop::Expansion)?;
                                            let mut next = current.copy(owner)?;
                                            install(
                                                native,
                                                producers,
                                                &mut next,
                                                thread,
                                                awaited.event,
                                                production,
                                                (After::Enter(awaited.then), owner, candidates),
                                            )?;
                                            push(&mut frontier, next, owner)?;
                                        }
                                    }
                                }
                            }
                            Action::Compensation { template, retry } => {
                                let actors = super::roles::actors_for_role(
                                    native,
                                    &current,
                                    thread,
                                    native.program.template(template)?.role,
                                )?;
                                let alternatives = super::compensation::extend(
                                    native,
                                    &current,
                                    thread,
                                    (template, retry),
                                    producers,
                                    candidates,
                                )?;
                                let alternatives = super::roles::compensation_by_owner(
                                    alternatives,
                                    actors,
                                    thread,
                                    owner,
                                )?;
                                for next in alternatives {
                                    push(&mut frontier, next, owner)?;
                                }
                            }
                            Action::Finish => {
                                if !native.finish(&mut current, thread, producers, candidates)? {
                                    return Ok(false);
                                }
                                push(&mut frontier, current, owner)?;
                            }
                            Action::End => {
                                current.threads[index].status = Status::Complete;
                                super::topology::normalize(&mut current, native.program(), owner)?;
                                push(&mut frontier, current, owner)?;
                            }
                        }
                        Ok(true)
                    }
                    Status::Waiting(parallel) => {
                        if native.join_enabled(&configuration, parallel, producers, candidates)? {
                            let mut next = configuration.copy(owner)?;
                            native.join(&mut next, parallel, producers, candidates)?;
                            push(&mut frontier, next, owner)?;
                            Ok(true)
                        } else {
                            Ok(false)
                        }
                    }
                    Status::Complete | Status::Cancelled => Ok(false),
                }
            })();
            match result {
                Ok(progress) => advanced |= progress,
                Err(original) if dependency_unvisited(&original) => {
                    // A native await timeout may already have been enqueued
                    // before its matched event's lazy read deferred. That real
                    // alternative is progress, not a fabricated producer.
                    advanced |= frontier.entries.len() > before;
                    let selection = native.points.take_selection();
                    if dependency.is_none() {
                        dependency = Some((original, selection));
                    }
                }
                Err(original) => return Err(original),
            }
        }
        #[cfg(test)]
        if advanced {
            probe::record(probe::Event::Ordinary { visit: visit_index });
        }
        advanced |= queue_steps(
            native,
            &configuration,
            producers,
            candidates,
            &mut frontier,
            &mut queue_contexts[queue_context],
            owner,
        )?;
        if !advanced {
            let continued = continue_blocked(
                native,
                &configuration,
                blocked_receives,
                candidates,
                &mut frontier,
                owner,
            )?;
            if !continued && !frontier.defer_terminal(visit_index) {
                native.finish_configuration(&configuration, warnings, owner)?;
                #[cfg(test)]
                probe::record(probe::Event::Projected {
                    visit: visit_index,
                    debt: dependency.as_ref().map(|_| visit_index),
                });
                if let Some(original) = dependency.take() {
                    return return_dependency(original, owner);
                }
            }
        }
        visited[visit_index].dependency = dependency;
        // The native adapter supplies all actual binding, queue and report
        // roots of every surviving configuration. Collection changes no
        // consumed counter and cannot merge contexts with reused ordinals.
        native.collect(
            producers,
            frontier
                .entries
                .iter()
                .map(|entry| &entry.configuration)
                .chain(visited.iter().map(|entry| &entry.configuration)),
            &queue_contexts,
            activation,
        )?;
    }
    Ok(())
}

#[implements("FR-226-AC-9", "FR-226-AC-11", "FR-226-AC-13")]
#[implements("FR-226-AC-9", "FR-226-AC-11", "FR-226-AC-13")]
fn install(
    native: &super::native::Native<'_, '_, '_>,
    producers: &mut Producers<'_>,
    configuration: &mut Configuration,
    thread: ThreadIndex,
    node: ProtocolNodeId,
    production: Production,
    execution: (After, &DiagnosticBudget, &mut CandidateCount),
) -> Result<(), Stop> {
    let (after, owner, candidates) = execution;
    native.observe_summary(configuration, thread, &production.effect, producers)?;
    match production.queue {
        QueueUpdate::None => {}
        QueueUpdate::Change(change) => configuration.queues.apply(change, owner)?,
        QueueUpdate::State(queues) => configuration.queues = queues,
    }
    let current = configuration
        .threads
        .get_mut(thread.0)
        .ok_or_else(|| ProtocolRefusal::fault("a-production-belongs-to-its-native-thread"))
        .map_err(Stop::Invariant)?;
    match production.progress {
        Progress::Resume => {}
        Progress::Complete | Progress::Message { .. } => {
            if let Progress::Message { node, ordinal } = production.progress {
                current.control.advance_message(node, ordinal, owner)?;
            }
            if let Some(producer) = production.producer {
                current
                    .bindings
                    .bind(node, Binding::Produced(producer), owner)?;
            }
            match after {
                After::Node(node) => current.control.after_producer(node),
                After::Enter(node) => current.control.enter(node),
            }
        }
    }
    if matches!(
        production.progress,
        Progress::Complete | Progress::Message { .. }
    ) {
        // Commit closure is folded after the actual binding and before any
        // record-driven activation/forward registration of this same step.
        super::fold::after_record(native, configuration, thread, node, producers, candidates)?;
    }
    configuration.record_send(native, thread, node, true, owner)?;
    append_trace(
        &mut configuration.trace,
        Trace::Produced {
            thread,
            node,
            producer: production.producer,
            effect: production.effect,
            actor: production.actor,
        },
        owner,
    )
    .map_err(Stop::from)
}

impl Configuration {
    #[implements("FR-226-AC-11", "FR-226-AC-13")]
    pub(super) fn empty(owner: &DiagnosticBudget) -> Result<Self, ProjectionStop> {
        owner.retain(256).map_err(ProjectionStop::Owned)?;
        Ok(Self {
            threads: Vec::new(),
            parallels: Vec::new(),
            queues: Queues::new(),
            lifecycle: Default::default(),
            trace: Vec::new(),
            summary: super::summary::Summary::new(owner)?,
            sends: super::send_history::SendHistory::new(),
            queue_context: None,
        })
    }

    fn record_send(
        &mut self,
        native: &super::native::Native<'_, '_, '_>,
        thread: ThreadIndex,
        node: ProtocolNodeId,
        produced: bool,
        owner: &DiagnosticBudget,
    ) -> Result<(), Stop> {
        work(
            owner,
            native
                .program
                .messages
                .len()
                .checked_add(1)
                .ok_or_else(overflow)?,
        )?;
        if !native
            .program
            .messages
            .get(&node)
            .is_some_and(|message| message.from.is_none())
        {
            return Ok(());
        }
        let start = self
            .threads
            .get(thread.0)
            .ok_or_else(|| ProtocolRefusal::fault("a-send-history-row-has-its-original-thread"))?
            .start;
        self.sends.record(start, node, produced, owner)?;
        Ok(())
    }

    /// Queue senders and the threads retained by actual witness events remain
    /// roots even when their current runtime binding or branch has retired.
    #[implements("FR-226-AC-9", "FR-226-AC-11", "FR-226-AC-13")]
    #[implements("FR-226-AC-11", "FR-226-AC-13")]
    pub(super) fn visit_roots(
        &self,
        owner: &DiagnosticBudget,
        mut visit: impl FnMut(ProducerIndex) -> Result<(), Stop>,
    ) -> Result<(), Stop> {
        work(owner, self.threads.len())?;
        for thread in &self.threads {
            if !thread.alive {
                continue;
            }
            visit(thread.start)?;
            visit(thread.over)?;
            if let Some(Binding::Produced(trigger)) = thread.trigger {
                visit(trigger)?;
            }
            work(owner, thread.captures.len())?;
            for capture in &thread.captures {
                if let Binding::Produced(capture) = capture {
                    visit(*capture)?;
                }
            }
            for (_, binding) in thread.bindings.entries(owner)? {
                if let Binding::Produced(producer) = binding {
                    visit(producer)?;
                }
            }
        }
        work(owner, self.trace.len())?;
        for event in &self.trace {
            let thread = match event {
                Trace::Produced {
                    thread, producer, ..
                } => {
                    if let Some(producer) = producer {
                        visit(*producer)?;
                    }
                    *thread
                }
                Trace::Compensation { thread, record, .. } => {
                    if let Some(record) = record {
                        visit(*record)?;
                    }
                    *thread
                }
                Trace::Rejected { thread, .. }
                | Trace::Role { thread, .. }
                | Trace::Activation { thread } => *thread,
                Trace::Fork { parent, .. } | Trace::Join { parent, .. } => *parent,
            };
            let thread = self
                .threads
                .get(thread.0)
                .ok_or_else(|| {
                    ProtocolRefusal::fault("a-witness-retains-its-original-thread-context")
                })
                .map_err(Stop::Invariant)?;
            visit(thread.start)?;
        }
        for (start, _, _) in self.sends.entries() {
            work(owner, 1)?;
            visit(*start)?;
        }
        super::lifecycle::visit_instance_roots(&self.lifecycle, owner, &mut visit)?;
        self.queues.visit_roots(owner, visit)
    }

    #[implements("FR-226-AC-13")]
    pub(super) fn copy(&self, owner: &DiagnosticBudget) -> Result<Self, ProjectionStop> {
        let mut threads = capacity(self.threads.len(), owner)?;
        for thread in &self.threads {
            let ready = thread.copy(owner)?;
            push_ready(&mut threads, ready, 256, owner)?;
        }
        let mut parallels = capacity(self.parallels.len(), owner)?;
        for parallel in &self.parallels {
            let mut children = reserve(parallel.children.len(), 8, owner)?;
            children.extend_from_slice(&parallel.children);
            let ready = Parallel {
                parent: parallel.parent,
                node: parallel.node,
                ordinal: parallel.ordinal,
                children,
                joined: parallel.joined,
                alive: parallel.alive,
            };
            push_ready(&mut parallels, ready, 256, owner)?;
        }
        let mut trace = capacity(self.trace.len(), owner)?;
        for event in &self.trace {
            let ready = event.copy(owner)?;
            push_ready(&mut trace, ready, 256, owner)?;
        }
        Ok(Self {
            threads,
            parallels,
            queues: self.queues.copy(owner)?,
            lifecycle: super::lifecycle::copy_instances(&self.lifecycle, owner)?,
            trace,
            queue_context: self.queue_context,
            summary: self.summary.copy(owner)?,
            sends: self.sends.copy(owner)?,
        })
    }
}
impl Thread {
    #[implements("FR-226-AC-13")]
    fn copy(&self, owner: &DiagnosticBudget) -> Result<Self, ProjectionStop> {
        let mut captures = reserve(self.captures.len(), 16, owner)?;
        captures.extend_from_slice(&self.captures);
        super::native::admit_path(&self.path, owner)?;
        Ok(Self {
            path: self.path.clone(),
            start: self.start,
            over: self.over,
            trigger: self.trigger,
            captures,
            bindings: self.bindings.fork(owner)?,
            control: self.control.copy(owner)?,
            status: self.status,
            parent: self.parent,
            alive: self.alive,
            branch: self.branch,
        })
    }
}
impl Trace {
    #[implements("FR-226-AC-11", "FR-226-AC-13")]
    fn copy(&self, owner: &DiagnosticBudget) -> Result<Self, ProjectionStop> {
        Ok(match self {
            Self::Produced {
                thread,
                node,
                producer,
                effect,
                actor,
            } => Self::Produced {
                thread: *thread,
                node: *node,
                producer: *producer,
                effect: effect.copy(owner)?,
                actor: *actor,
            },
            Self::Compensation {
                thread,
                registration,
                record,
                kind,
                effect,
                actor,
            } => Self::Compensation {
                thread: *thread,
                registration: super::lifecycle::copy_registered(registration, owner)?,
                actor: *actor,
                record: *record,
                kind: *kind,
                effect: effect
                    .as_ref()
                    .map(|effect| effect.copy(owner))
                    .transpose()?,
            },
            Self::Activation { thread } => Self::Activation { thread: *thread },
            Self::Role {
                thread,
                role,
                object,
                kind,
            } => Self::Role {
                thread: *thread,
                role: *role,
                object: *object,
                kind: *kind,
            },
            Self::Rejected { thread, node } => Self::Rejected {
                thread: *thread,
                node: *node,
            },
            Self::Fork { parent, parallel } => Self::Fork {
                parent: *parent,
                parallel: *parallel,
            },
            Self::Join { parent, parallel } => Self::Join {
                parent: *parent,
                parallel: *parallel,
            },
        })
    }
}
pub(super) fn append_trace(
    trace: &mut Vec<Trace>,
    event: Trace,
    owner: &DiagnosticBudget,
) -> Result<(), ProjectionStop> {
    owner.retain(256).map_err(ProjectionStop::Owned)?;
    trace
        .try_reserve_exact(1)
        .map_err(|_| allocation::<Trace>(trace.len() + 1))?;
    trace.push(event);
    Ok(())
}
#[implements("FR-226-AC-10", "FR-226-AC-13", "FR-226-AC-16")]
fn continue_blocked(
    native: &super::native::Native<'_, '_, '_>,
    configuration: &Configuration,
    blocked_receives: Vec<(ThreadIndex, ProtocolNodeId)>,
    candidates: &mut CandidateCount,
    frontier: &mut Frontier,
    owner: &DiagnosticBudget,
) -> Result<bool, Stop> {
    let mut continued = false;
    for (thread, node) in blocked_receives {
        if !super::closure::rejected_sender_closed(configuration, thread, node, native)? {
            continue;
        }
        candidates
            .charge(&mut super::admission::diagnostic_context(owner))
            .map_err(super::native::Stop::Expansion)?;
        let mut next = configuration.copy(owner)?;
        match next.threads[thread.0].control.next(native.program, owner)? {
            Action::Producer(actual) if actual == node => {}
            _ => {
                return Err(ProtocolRefusal::fault(
                    "a-closed-receive-keeps-its-native-structural-position",
                )
                .into())
            }
        }
        next.threads[thread.0]
            .bindings
            .bind(node, Binding::Rejected, owner)?;
        next.threads[thread.0].control.after_producer(node);
        append_trace(&mut next.trace, Trace::Rejected { thread, node }, owner)?;
        push(frontier, next, owner)?;
        #[cfg(test)]
        probe::record(probe::Event::Blocked {
            visit: frontier.expanding.unwrap(),
        });
        continued = true;
    }
    Ok(continued)
}

/// A saved projection is either already visited or ahead of its probe in
/// the FIFO. Only new projections constitute ordinary queue progress.
#[implements("FR-226-AC-11", "FR-226-AC-12", "FR-226-AC-13", "FR-226-AC-16")]
fn queue_steps(
    native: &super::native::Native<'_, '_, '_>,
    configuration: &Configuration,
    producers: &Producers<'_>,
    candidates: &mut CandidateCount,
    frontier: &mut Frontier,
    context: &mut Vec<Queues>,
    owner: &DiagnosticBudget,
) -> Result<bool, Stop> {
    let mut advanced = false;
    for change in native.queue_changes(configuration, producers, candidates)? {
        #[cfg(test)]
        probe::record(probe::Event::Queue {
            visit: frontier.expanding.unwrap(),
            duplicate: matches!(&change, super::queue::Change::Duplicate { .. }),
        });
        let mut next = configuration.copy(owner)?;
        next.queues.apply(change, owner)?;
        let mut kind = EntryKind::Ordinary;
        for previous in context.iter() {
            candidates
                .charge(&mut super::admission::diagnostic_context(owner))
                .map_err(super::native::Stop::Expansion)?;
            if previous.same_delivery_projection(
                &next.queues,
                native.delivery_reads.is_none_or(|reads| !reads.is_empty()),
                owner,
            )? {
                kind = EntryKind::Probe;
                #[cfg(test)]
                probe::record(probe::Event::Pending {
                    source: frontier.expanding.unwrap(),
                });
                break;
            }
        }
        if kind == EntryKind::Ordinary {
            let saved = next.queues.copy(owner)?;
            push_ready(context, saved, 256, owner)?;
            advanced = true;
        }
        enqueue(frontier, next, kind, owner)?;
    }
    Ok(advanced)
}

impl Frontier {
    /// Only called after ordinary steps and rejected-sender continuations
    /// have been exhausted. The last probe then decides terminal fallback.
    #[implements("FR-226-AC-12", "FR-226-AC-16")]
    fn defer_terminal(&mut self, visit: usize) -> bool {
        if let Some(last) = self.entries.back_mut() {
            if last.source == Some(visit) && last.kind == EntryKind::Probe {
                last.kind = EntryKind::FinalProbe;
                return true;
            }
        }
        false
    }
}

#[implements("FR-226-AC-11", "FR-226-AC-13")]
fn push(
    frontier: &mut Frontier,
    mut configuration: Configuration,
    owner: &DiagnosticBudget,
) -> Result<(), ProjectionStop> {
    configuration.queue_context = None;
    configuration.sends.retain_starts(
        |start| {
            for thread in &configuration.threads {
                work(owner, 1)?;
                if thread.alive && thread.start == start {
                    return Ok(true);
                }
            }
            Ok(false)
        },
        owner,
    )?;
    for (index, thread) in configuration.threads.iter().enumerate() {
        if !thread.alive || matches!(thread.status, Status::Complete | Status::Cancelled) {
            configuration.summary.retire(ThreadIndex(index), owner)?;
        }
    }
    for (index, parallel) in configuration.parallels.iter().enumerate() {
        if !parallel.alive {
            configuration
                .summary
                .retire_parallel(ParallelIndex(index), owner)?;
        }
    }
    enqueue(frontier, configuration, EntryKind::Ordinary, owner)
}
#[implements("FR-226-AC-12", "FR-226-AC-13")]
fn enqueue(
    frontier: &mut Frontier,
    configuration: Configuration,
    kind: EntryKind,
    owner: &DiagnosticBudget,
) -> Result<(), ProjectionStop> {
    let entries = frontier.entries.len().checked_add(1).ok_or_else(overflow)?;
    work(owner, 1)?;
    // Existing configuration and reference, optional source ID and kind.
    owner
        .retain(256 + 8 + 1 + 8 + 1)
        .map_err(ProjectionStop::Owned)?;
    frontier
        .entries
        .try_reserve_exact(1)
        .map_err(|_| allocation::<Entry>(entries))?;
    frontier.entries.push_back(Entry {
        configuration,
        source: frontier.expanding,
        kind,
    });
    Ok(())
}
pub(super) fn reserve<T>(
    entries: usize,
    entry: u64,
    owner: &DiagnosticBudget,
) -> Result<Vec<T>, ProjectionStop> {
    work(owner, entries)?;
    let bytes = u64::try_from(entries)
        .ok()
        .and_then(|n| n.checked_mul(entry))
        .and_then(|n| n.checked_add(256))
        .ok_or_else(overflow)?;
    owner.retain(bytes).map_err(ProjectionStop::Owned)?;
    let mut values = Vec::new();
    values
        .try_reserve_exact(entries)
        .map_err(|_| allocation::<T>(entries))?;
    Ok(values)
}

/// Physical capacity for a sequence whose actual children may still refuse.
/// Only the real header exists here; initialized slots are admitted at push.
#[implements("FR-226-AC-13")]
pub(super) fn capacity<T>(
    entries: usize,
    owner: &DiagnosticBudget,
) -> Result<Vec<T>, ProjectionStop> {
    entries
        .checked_mul(std::mem::size_of::<T>())
        .ok_or_else(overflow)?;
    owner.retain(256).map_err(ProjectionStop::Owned)?;
    let mut values = Vec::new();
    capacity_room(&mut values, entries, owner)?;
    Ok(values)
}

#[implements("FR-226-AC-13")]
pub(super) fn capacity_room<T>(
    values: &mut Vec<T>,
    additional: usize,
    owner: &DiagnosticBudget,
) -> Result<(), ProjectionStop> {
    let entries = values.len().checked_add(additional).ok_or_else(overflow)?;
    if entries <= values.capacity() {
        return Ok(());
    }
    let requested = entries
        .checked_mul(std::mem::size_of::<T>())
        .ok_or_else(overflow)?;
    if requested != 0 {
        work(owner, 0)?;
    }
    values
        .try_reserve_exact(additional)
        .map_err(|_| allocation::<T>(entries))
}

/// Admit one ACTUALLY ready element immediately before growth and push.
#[implements("FR-226-AC-13")]
pub(super) fn push_ready<T>(
    values: &mut Vec<T>,
    ready: T,
    entry: u64,
    owner: &DiagnosticBudget,
) -> Result<(), ProjectionStop> {
    values
        .len()
        .checked_add(1)
        .and_then(|entries| entries.checked_mul(std::mem::size_of::<T>()))
        .ok_or_else(overflow)?;
    work(owner, 1)?;
    owner.retain(entry).map_err(ProjectionStop::Owned)?;
    capacity_room(values, 1, owner)?;
    values.push(ready);
    Ok(())
}
pub(super) fn allocation<T>(entries: usize) -> ProjectionStop {
    match entries.checked_mul(std::mem::size_of::<T>()) {
        Some(requested) => {
            ProjectionStop::Native(ModelKeyError::Encoding(EncodingRefusal::Allocation {
                requested,
            }))
        }
        None => overflow(),
    }
}
pub(super) fn work(owner: &DiagnosticBudget, units: usize) -> Result<(), ProjectionStop> {
    owner
        .bounds()
        .poll()
        .map_err(fsl_foundation::budget::BudgetStop::from)
        .map_err(ProjectionStop::Owned)
}
pub(super) fn overflow() -> ProjectionStop {
    ProjectionStop::Native(ModelKeyError::SizeOverflow)
}

#[cfg(test)]
#[path = "driver/ready_tests.rs"]
mod ready_tests;
