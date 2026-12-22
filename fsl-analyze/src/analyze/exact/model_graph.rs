// SPDX-License-Identifier: AGPL-3.0-or-later
//! The producer's own breadth-first model graph for subject admission
//! (FR-1051 P-5): states reached from every initial state, labelled by the
//! key the reading chooses, with each state's target reading and its
//! positive-probability choices. The checker builds its graph with its own
//! code; neither calls the other.

pub(super) use crate::engine_kernel::on_each_instancing::poll;
use std::collections::{BTreeMap, BTreeSet, VecDeque};

use crate::exact_probabilistic::ItemExec;
use filament_checked::model::probabilistic::CheckedPredicate;
use filament_checked::model::task::Workload;
use filament_exact::{Cancel, ObjectReference, Rational};
use filament_semantic_value::identity_limits::IdentityLimits;
use fsl_eval::context::EvalContext;
use fsl_eval::simulation::model::{ModelSimState, ModelSystem, PredicateReading, Unsteppable};
use fsl_eval::simulation::TransitionSystem;
use fsl_replay::{
    ExactProbBuildIssue, ExactProbabilityGraphError, ProbabilityDocumentError,
    ProbabilityDocumentLimit,
};
use ix_trace_rs::implements;

/// One positive-probability successor.
pub(super) struct Edge {
    pub(super) target: Vec<u8>,
    pub(super) probability: Rational,
}

/// One reached state: its target reading and its choices.
pub(super) struct Node {
    /// `Some(true)` at a target, `Some(false)` at a non-target state with no
    /// choice, `None` otherwise.
    pub(super) terminal: Option<bool>,
    pub(super) choices: Vec<Vec<Edge>>,
}

/// A built graph.
pub(super) struct Graph {
    pub(super) initials: Vec<Vec<u8>>,
    pub(super) states: BTreeMap<Vec<u8>, Node>,
}

/// Why a build stopped: a typed refusal the reading reports as it is, or a
/// graph shape the reading maps itself.
#[derive(Debug)]
pub(super) enum Built {
    Refused(ProbabilityDocumentError),
    Graph(ExactProbabilityGraphError),
}

/// A model expansion stop keeps its portable record when the kernel provides
/// one; other expansion failures retain the build issue that describes them.
fn expansion_stop(
    exec: &EvalContext<'_>,
    stop: fsl_eval::simulation::ExpansionStop,
) -> ProbabilityDocumentError {
    match stop.kernel {
        Some(kernel) => super::candidate::stop_error(exec, *kernel),
        None => ProbabilityDocumentError::Build(Box::new(ExactProbBuildIssue::Expansion(stop))),
    }
}

impl From<ProbabilityDocumentError> for Built {
    fn from(error: ProbabilityDocumentError) -> Self {
        Self::Refused(error)
    }
}

/// The execution context and working storage one admission spends.
pub(super) struct Scope<'a, 'e> {
    pub(super) item: &'a ItemExec<'e>,
    pub(super) exec: &'a mut EvalContext<'e>,
    pub(super) storage: &'a mut u64,
}

fn poll_item(item: &ItemExec<'_>) -> Result<(), ProbabilityDocumentError> {
    item.poll().map_err(ProbabilityDocumentError::Stopped)
}

/// What the reading supplies to the build.
pub(super) trait Reading {
    /// The label of `state`.
    fn key(
        &mut self,
        scope: &mut Scope<'_, '_>,
        state: &ModelSimState,
        binding: Option<&ObjectReference>,
    ) -> Result<Vec<u8>, ProbabilityDocumentError>;
    /// Admit `bytes` of retained graph storage.
    fn reserve(
        &mut self,
        scope: &mut Scope<'_, '_>,
        bytes: usize,
    ) -> Result<(), ProbabilityDocumentError>;
    /// Visit an expanded state, with its target reading when the reading
    /// visits after it.
    fn visit(
        &mut self,
        scope: &mut Scope<'_, '_>,
        key: &[u8],
        state: &ModelSimState,
        terminal: Option<bool>,
        binding: Option<&ObjectReference>,
    ) -> Result<(), ProbabilityDocumentError>;
}

/// The build's question.
#[derive(Clone, Copy)]
pub(super) struct Question<'a> {
    pub(super) target: Option<&'a CheckedPredicate>,
    pub(super) binding: Option<&'a ObjectReference>,
    /// Additional `over` instances. Each gets its own keys and predicate reads.
    pub(super) additional_bindings: &'a [ObjectReference],
    pub(super) workload: Option<&'a Workload>,
    pub(super) stop_at_target: bool,
    pub(super) visit_after_target: bool,
    pub(super) states: usize,
    pub(super) edges: usize,
    pub(super) storage_bytes: u64,
    pub(super) identity: IdentityLimits,
    /// Where given, only these labels are expanded (FSpec FR-411 "Evidence
    /// on a partial product"): every other reached state has its target read
    /// and is kept with no choices, is never visited, and `states` bounds
    /// nothing.
    pub(super) expand: Option<&'a BTreeSet<Vec<u8>>>,
}

/// The document refusal for a kernel `stop`: the caller's cancellation cause
/// where it tripped, else the stop's record. A semantic stop is a malformed
/// operation, and a physical stop its encoding refusal; none is a verdict.
pub(super) fn kernel_stop(
    exec: &EvalContext<'_>,
    cancel: &Cancel,
    stop: filament_exact::Stop,
) -> ProbabilityDocumentError {
    if let Some(cause) = cancel.tripped() {
        return ProbabilityDocumentError::Cancelled(cause);
    }
    match exec.route().stop_record(stop) {
        Ok(record) => ProbabilityDocumentError::Stopped(record),
        Err(fsl_foundation::stop_record::NotAStop(stop)) => match stop {
            filament_exact::Stop::Physical(filament_exact::PhysicalStop::Allocation {
                requested_bytes,
            }) => ProbabilityDocumentError::KeyEncoding(
                fsl_foundation::diagnostic::EncodingRefusal::Allocation {
                    requested: requested_bytes,
                },
            ),
            filament_exact::Stop::Physical(_) => ProbabilityDocumentError::KeySizeOverflow,
            _ => ProbabilityDocumentError::Malformed,
        },
    }
}

/// Charge `bytes` of working storage against `bound`.
pub(super) fn charge(
    used: &mut u64,
    bound: u64,
    bytes: u64,
) -> Result<(), ProbabilityDocumentError> {
    let actual = used.saturating_add(bytes);
    if actual > bound {
        return Err(ProbabilityDocumentError::Limit {
            limit: ProbabilityDocumentLimit::StorageBytes,
            bound,
            actual,
        });
    }
    *used = actual;
    Ok(())
}

/// The successors of `state`: one row per scheduled action, or one row for
/// the workload's weighted steps; no row at a state with no move.
pub(super) fn distributions(
    system: &ModelSystem<'_>,
    state: &ModelSimState,
    workload: Option<&Workload>,
    identity: IdentityLimits,
    scope: &mut Scope<'_, '_>,
) -> Result<Vec<Vec<(Rational, ModelSimState)>>, ProbabilityDocumentError> {
    if let Some(workload) = workload {
        let workload = super::claim_subject::evaluator_workload(system, workload)
            .ok_or(ProbabilityDocumentError::Unsupported)?;
        let steps = system
            .weighted_steps_with_budget(state, workload, identity, scope.exec)
            .map_err(|error| super::candidate::expansion_refusal(scope.exec, error))?
            .map_err(|stop| unsteppable(system, stop, scope.exec.bounds(), scope.exec.builder()))?;
        let single_step = steps.len() == 1;
        let mut stutter = false;
        let mut row = Vec::with_capacity(steps.len());
        for step in steps {
            poll_item(scope.item)?;
            stutter |= matches!(
                step.transition,
                fsl_eval::simulation::model::TransitionId::Stutter
            );
            row.push((step.probability, step.post));
        }
        if stutter {
            return if single_step {
                Ok(Vec::new())
            } else {
                Err(ProbabilityDocumentError::Unsupported)
            };
        }
        return Ok(vec![row]);
    }
    let actions = system
        .actions_with_budget(state, identity, scope.exec)
        .map_err(|error| super::candidate::expansion_refusal(scope.exec, error))?
        .map_err(|_| {
            ProbabilityDocumentError::Build(Box::new(ExactProbBuildIssue::UndecidedSuccessor))
        })?;
    let mut rows = Vec::with_capacity(actions.len());
    for action in actions {
        poll_item(scope.item)?;
        let mut row = Vec::with_capacity(action.draws.len());
        for draw in action.draws {
            poll_item(scope.item)?;
            if draw.probability.is_zero() {
                continue;
            }
            let [(_, successor)] = <[_; 1]>::try_from(draw.successors)
                .map_err(|_| ProbabilityDocumentError::Unsupported)?;
            row.push((draw.probability, successor));
        }
        rows.push(row);
    }
    Ok(rows)
}

/// A step the model owner could not take.
pub(super) fn unsteppable(
    system: &ModelSystem<'_>,
    stop: Unsteppable,
    bounds: &filament_exact::Bounds,
    storage: &filament_exact::StorageBudget,
) -> ProbabilityDocumentError {
    ProbabilityDocumentError::Build(Box::new(match stop {
        Unsteppable::NotMarkov(cause) => ExactProbBuildIssue::NotMarkov(cause),
        Unsteppable::UndecidedSuccessor(_) => ExactProbBuildIssue::UndecidedSuccessor,
    }))
    .retain_reference_output(system, bounds, storage)
}

fn sizes() -> (usize, usize, usize) {
    // A pending (label, state) pair, a seen label, and one retained state:
    // its label, its target reading and its choices.
    (
        std::mem::size_of::<(fsl_replay::ProbabilityProductKey, ModelSimState)>(),
        std::mem::size_of::<fsl_replay::ProbabilityProductKey>(),
        std::mem::size_of::<(
            fsl_replay::ProbabilityProductKey,
            (Option<bool>, Vec<Vec<Edge>>),
        )>(),
    )
}

fn overflow() -> Built {
    Built::Graph(ExactProbabilityGraphError::TooManyEdges)
}

/// Build the graph breadth-first from all admitted initial states.
#[implements(
    "FR-203-AC-23",
    "FR-203-AC-24",
    "FR-203-AC-25",
    "FR-203-AC-26",
    "FR-203-AC-27"
)]
pub(super) fn build(
    system: &ModelSystem<'_>,
    question: Question<'_>,
    reading: &mut dyn Reading,
    scope: &mut Scope<'_, '_>,
) -> Result<Graph, Built> {
    poll_item(scope.item)?;
    let initials = system
        .try_initial(scope.exec)
        .map_err(|stop| Built::Refused(expansion_stop(scope.exec, stop)))?;
    if initials.is_empty() {
        return Err(Built::Graph(ExactProbabilityGraphError::NoInitialState));
    }
    if question.states == 0 {
        return Err(Built::Graph(ExactProbabilityGraphError::LimitReached));
    }
    let (pair, label, entry) = sizes();
    let binding_count = 1_usize.saturating_add(question.additional_bindings.len());
    let mut roots = Vec::with_capacity(initials.len().saturating_mul(binding_count));
    let mut pending = VecDeque::new();
    let mut seen = BTreeSet::new();
    let bindings =
        std::iter::once(question.binding).chain(question.additional_bindings.iter().map(Some));
    for binding in bindings {
        poll_item(scope.item)?;
        for initial in &initials {
            poll_item(scope.item)?;
            let root = reading.key(scope, initial, binding)?;
            reading.reserve(
                scope,
                root.len()
                    .checked_mul(2)
                    .and_then(|bytes| bytes.checked_add(pair))
                    .and_then(|bytes| bytes.checked_add(label))
                    .ok_or_else(overflow)?,
            )?;
            if seen.insert(root.clone()) {
                roots.push(root.clone());
                pending.push_back((root, initial.clone(), binding));
            }
        }
    }
    let mut states = BTreeMap::new();
    let mut edges = 0_usize;
    while let Some((key, state, binding)) = pending.pop_front() {
        poll_item(scope.item)?;
        let expanded = question
            .expand
            .is_none_or(|named| named.contains(key.as_slice()));
        if expanded && !question.visit_after_target {
            reading.visit(scope, &key, &state, None, binding)?;
        }
        let terminal = match question.target {
            Some(target) => {
                let readings = system
                    .state_predicates(&state, &[(target, binding)], scope.exec)
                    .map_err(|stop| match poll_item(scope.item) {
                        Err(error) => error,
                        Ok(()) => expansion_stop(scope.exec, stop),
                    })?;
                match readings.into_iter().next() {
                    Some(PredicateReading::True) => Some(true),
                    Some(PredicateReading::False) => None,
                    Some(PredicateReading::Refused(outcome)) => {
                        return Err(Built::Refused(ProbabilityDocumentError::Build(Box::new(
                            ExactProbBuildIssue::PredicateShared(outcome),
                        ))));
                    }
                    Some(PredicateReading::Undefined { cause, .. }) => {
                        return Err(Built::Refused(
                            ProbabilityDocumentError::UndefinedPredicate(cause),
                        ));
                    }
                    None => return Err(Built::Graph(ExactProbabilityGraphError::ExpansionRefused)),
                }
            }
            None => None,
        };
        if expanded && question.visit_after_target {
            reading.visit(scope, &key, &state, terminal, binding)?;
        }
        if !expanded || terminal.is_some() && question.stop_at_target {
            reading.reserve(scope, entry)?;
            states.insert(
                key,
                Node {
                    terminal,
                    choices: Vec::new(),
                },
            );
            continue;
        }
        let rows = distributions(
            system,
            &state,
            question.workload,
            question.identity,
            scope,
        )?;
        if rows.is_empty() {
            reading.reserve(scope, entry)?;
            states.insert(
                key,
                Node {
                    terminal: terminal.or(Some(false)),
                    choices: Vec::new(),
                },
            );
            continue;
        }
        reading.reserve(
            scope,
            rows.len()
                .checked_mul(std::mem::size_of::<Vec<Edge>>())
                .ok_or_else(overflow)?,
        )?;
        let mut choices = Vec::with_capacity(rows.len());
        for row in rows {
            poll_item(scope.item)?;
            let mut choice = Vec::new();
            for (probability, successor) in row {
                poll_item(scope.item)?;
                if probability.is_zero() {
                    continue;
                }
                let target = reading.key(scope, &successor, binding)?;
                edges = edges.checked_add(1).ok_or_else(overflow)?;
                if edges > question.edges {
                    return Err(Built::Graph(ExactProbabilityGraphError::EdgeLimitReached));
                }
                reading.reserve(
                    scope,
                    target
                        .len()
                        .checked_add(std::mem::size_of::<Edge>())
                        .ok_or_else(overflow)?,
                )?;
                if !seen.contains(&target) {
                    if question.expand.is_none() && seen.len() >= question.states {
                        return Err(Built::Graph(ExactProbabilityGraphError::LimitReached));
                    }
                    reading.reserve(
                        scope,
                        target
                            .len()
                            .checked_add(label)
                            .and_then(|bytes| bytes.checked_add(pair))
                            .ok_or_else(overflow)?,
                    )?;
                    seen.insert(target.clone());
                    pending.push_back((target.clone(), successor, binding));
                }
                choice.push(Edge {
                    target,
                    probability,
                });
            }
            choices.push(choice);
        }
        reading.reserve(scope, entry)?;
        states.insert(key, Node { terminal, choices });
    }
    Ok(Graph {
        initials: roots,
        states,
    })
}

/// Kahn's order over the graph's edges; `Cycle` when a cycle leaves some
/// state unordered.
pub(super) fn topological_order(
    graph: &Graph,
    item: &ItemExec<'_>,
) -> Result<Vec<Vec<u8>>, ProbabilityDocumentError> {
    let missing = || ProbabilityDocumentError::Graph(ExactProbabilityGraphError::MissingSuccessor);
    let mut indegree: BTreeMap<&[u8], usize> = BTreeMap::new();
    for key in graph.states.keys() {
        poll_item(item)?;
        indegree.insert(key, 0);
    }
    for node in graph.states.values() {
        poll_item(item)?;
        for edge in node.choices.iter().flatten() {
            poll_item(item)?;
            let count = indegree
                .get_mut(edge.target.as_slice())
                .ok_or_else(missing)?;
            *count = count.checked_add(1).ok_or(ProbabilityDocumentError::Graph(
                ExactProbabilityGraphError::TooManyEdges,
            ))?;
        }
    }
    let mut ready: BTreeSet<&[u8]> = BTreeSet::new();
    for (key, degree) in &indegree {
        poll_item(item)?;
        if *degree == 0 {
            ready.insert(*key);
        }
    }
    let mut order = Vec::with_capacity(graph.states.len());
    while let Some(key) = ready.pop_first() {
        poll_item(item)?;
        order.push(key.to_vec());
        let node = graph.states.get(key).ok_or_else(missing)?;
        for edge in node.choices.iter().flatten() {
            poll_item(item)?;
            let count = indegree
                .get_mut(edge.target.as_slice())
                .ok_or_else(missing)?;
            *count = count.checked_sub(1).ok_or_else(missing)?;
            if *count == 0 {
                ready.insert(edge.target.as_slice());
            }
        }
    }
    if order.len() == graph.states.len() {
        Ok(order)
    } else {
        // A cyclic graph is outside the acyclic profiles.
        Err(ProbabilityDocumentError::Unsupported)
    }
}
