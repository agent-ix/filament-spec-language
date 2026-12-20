// SPDX-License-Identifier: AGPL-3.0-or-later
//! The original digital graph decision and replay order under its native owner.

use filament_checked::model::state_graph::{PredicateRole, StateGraphFormView};
use filament_exact::{ObjectReference, Stop};
use fsl_eval::context::EvalContext;
use fsl_eval::simulation::model::{ModelSystem, TimedState, TimedSystem};
use fsl_replay_base::model_check::state_graph as graph;
use ix_trace_rs::implements;

use super::digital_state_graph::DigitalStateGraph;
use crate::exact_numbers::Numbers;

use fsl_foundation::budget::OutputAdmission;
use fsl_replay_base::certificate::subject::vocabulary::{SubjectPackage, TimedReplay};
use fsl_replay_base::model_check::graph_replay_request::GraphRunRequest;
use fsl_replay_base::model_check::outcome::RunStats;
use fsl_replay_certificate_check::execute::ReplayRefusal;

/// An actual all-instances digital holding result. Only the native execution
/// below constructs one; observations cannot relabel it or supply its scope.
///
/// ```compile_fail,E0451
/// use fsl_replay_engine::model_check::digital_graph_execution::DigitalGraphHolding;
/// use fsl_replay_base::model_check::graph_replay_request::GraphRunRequest;
/// use fsl_replay_base::certificate::subject::vocabulary::TimedReplay;
/// use fsl_replay_base::model_check::{state_graph::GraphEvidence, outcome::RunStats};
/// use ix_trace_rs::trace;
/// #[trace("FR-289-AC-3")]
/// fn supplied<'r, 'p>(request: GraphRunRequest<'r, 'p>, reading: &'r TimedReplay,
///     evidence: GraphEvidence) -> DigitalGraphHolding<'r, 'p> {
///     DigitalGraphHolding { request, reading, evidence: Some(evidence), over: None, stats: RunStats::default() }
/// }
/// ```
pub struct DigitalGraphHolding<'r, 'p> {
    request: GraphRunRequest<'r, 'p>,
    reading: &'r TimedReplay,
    evidence: Option<graph::GraphEvidence>,
    over: Option<ObjectReference>,
    stats: RunStats,
    fingerprint: Option<(u8, [u8; 32], u64)>,
}

impl std::fmt::Debug for DigitalGraphHolding<'_, '_> {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.debug_struct("DigitalGraphHolding")
            .field("claim", &self.request.claim)
            .field("evidence", &self.evidence)
            .field("over", &self.over)
            .finish_non_exhaustive()
    }
}

impl<'r, 'p> DigitalGraphHolding<'r, 'p> {
    /// Native inexact exploration settings and its actual key-input count.
    pub fn fingerprint(&self) -> Option<(u8, [u8; 32], u64)> {
        self.fingerprint
    }
    /// The original checked selection used by this native execution.
    pub fn request(&self) -> GraphRunRequest<'r, 'p> {
        self.request
    }
    /// The original native clock reading.
    pub fn reading(&self) -> &'r TimedReplay {
        self.reading
    }
    /// The first holding instance's genuine witness evidence.
    pub fn evidence(&self) -> Option<&graph::GraphEvidence> {
        self.evidence.as_ref()
    }
    /// The original instance reference.
    pub fn over(&self) -> Option<&ObjectReference> {
        self.over.as_ref()
    }
    /// Original complete exploration counts.
    pub fn stats(&self) -> &RunStats {
        &self.stats
    }
    /// Consume the completion as observations, giving up native custody.
    pub fn into_observations(
        self,
    ) -> (
        Option<graph::GraphEvidence>,
        Option<ObjectReference>,
        RunStats,
    ) {
        (self.evidence, self.over, self.stats)
    }
}

/// Native digital execution either completes every instance or returns its
/// first refuting candidate for the existing independent refutation entry.
pub enum DigitalGraphExecution<'r, 'p> {
    /// Every admitted instance held and its witness replay reproduced.
    Holds(Box<DigitalGraphHolding<'r, 'p>>),
    /// First native refuting candidate; this data has no terminal standing.
    Candidate {
        /// Original candidate evidence.
        evidence: Box<graph::GraphEvidence>,
        /// The same candidate copy prepared for independent native row binding.
        candidate: Box<graph::GraphEvidence>,
        /// Original instance reference.
        over: Option<ObjectReference>,
        /// Original exploration counts.
        stats: RunStats,
        /// The original candidate's acquired replay DATA, not a replay observation.
        replay: Box<crate::graph_settlement_replay::GraphReplayData<'p>>,
    },
    /// No initial state or no admitted object instance.
    Vacuous(fsl_eval::simulation::model::TimedVacuity),
}

/// Original native refusal families, kept separate for the analyzer's existing map.
#[derive(Debug)]
pub enum DigitalGraphExecutionRefusal {
    /// Original subject admission failure.
    Admission(fsl_semantics::model::observation::AdmissionFailure),
    /// Original timed admission or instancing refusal.
    Timed(fsl_eval::simulation::model::TimedSubjectRefusal),
    /// Original initial-state construction stop.
    Construction(fsl_eval::simulation::ExpansionStop),
    /// Original graph exploration stop.
    Graph(super::digital_state_graph::DigitalGraphLimit),
    /// The original configured resident-store ceiling was insufficient.
    SpillMemory(u64),
    /// Original spill storage or cleanup failure.
    SpillStorage(fsl_replay_base::model_check::spill::SpillStorageError),
    /// The existing strict-clock precheck location.
    Strict(fsl_semantics::check::TimedSite),
    /// The existing digitisation decline.
    NotDigitisable(fsl_replay_base::not_digitisable::vocabulary::NotDigitisable),
    /// Original replay refusal.
    Replay(Box<ReplayRefusal>),
    /// The kernel stopped the execution under the route's bounds.
    Stopped(Stop),
    /// The original adapter's established invariant was not met.
    Invariant,
}

/// Execute the original digital graph and its instance loop once. The subject
/// is rebuilt from checked DATA; the callback only prepares the original
/// candidate's route data. Each holding replay completes before the next
/// instance begins.
#[implements("FR-289-AC-3", "FR-1051-AC-43")]
#[implements("FR-126-AC-33", "FR-126-AC-34", "FR-126-AC-35")]
pub fn execute_digital_graph<'r, 'p>(
    request: GraphRunRequest<'r, 'p>,
    reading: &'r TimedReplay,
    options: DigitalGraphOptions<'_>,
    prepare_replay: &mut impl FnMut(
        &graph::GraphEvidence,
        std::collections::BTreeMap<String, u64>,
    ) -> Result<
        crate::graph_settlement_replay::GraphReplayData<'p>,
        Box<ReplayRefusal>,
    >,
    ctx: &mut EvalContext<'_>,
    output: &mut OutputAdmission,
    accounting: &mut Result<
        fsl_replay_base::outcome::accounting::ItemAccounting,
        fsl_replay_base::outcome::accounting::AccountingError,
    >,
) -> Result<(DigitalGraphExecution<'r, 'p>, ModelSystem<'p>), DigitalGraphExecutionRefusal> {
    use DigitalGraphExecutionRefusal as R;
    let DigitalGraphOptions {
        fingerprint,
        spill_memory_ceiling_bytes,
        constraint,
        stage_limits,
    } = options;
    let (method, claim) = (request.method, request.claim);
    let SubjectPackage::Source { package, .. } = request.package else {
        return Err(R::Invariant);
    };
    if !reading.digital
        || method.state_constraint != constraint.is_some()
        || !package
            .checked()
            .state_graph_claims()
            .iter()
            .any(|own| std::ptr::eq(own, claim))
    {
        return Err(R::Invariant);
    }
    let system = ModelSystem::new(request.simulation(), ctx).map_err(R::Admission)?;
    update_accounting(accounting, |record| {
        record.set_limit(
            fsl_replay_base::result::terminal_data::ModelCheckLimit::MaxClocks.as_str(),
            reading.max_clocks.get(),
        )?;
        if let Some(key) = constraint.and_then(|name| system.constraint_node(name)) {
            record.set_constraint(fsl_package_base::wire_id::structural_id(&key))?;
        }
        Ok(())
    });
    let timed = TimedSystem::with_max_clocks(&system, &reading.model, reading.max_clocks, ctx)
        .map_err(R::Timed)?;
    if let Some(locus) =
        fsl_replay_certificate_check::not_digitisable::digital_closed_constraint(&timed)
    {
        return Err(R::Strict(locus));
    }
    let span = package
        .checker_record()
        .state_graph_claim_facts_of(claim)
        .map(|facts| facts.span())
        .ok_or(R::Invariant)?;
    if let Some(declined) =
        fsl_replay_certificate_check::not_digitisable::not_digitisable_from_state_graph(claim, span)
    {
        return Err(R::NotDigitisable(declined));
    }
    let initial_count = timed.initial(ctx).map_err(R::Construction)?.len();
    let instances = match claim.over() {
        None if initial_count == 0 => {
            drop(timed);
            return Ok((
                DigitalGraphExecution::Vacuous(
                    fsl_eval::simulation::model::TimedVacuity::NoInitialState,
                ),
                system,
            ));
        }
        None => vec![None],
        Some(parameter) => match fsl_eval::simulation::model::claim_start(
            initial_count,
            system.claim_instances(
                &filament_exact::ValueType::Reference(parameter.object().clone()),
                ctx.bounds(),
                ctx.builder(),
            ),
        ) {
            Ok(Ok(instances)) => instances.as_slice().iter().cloned().map(Some).collect(),
            Ok(Err(vacuity)) => {
                drop(timed);
                return Ok((DigitalGraphExecution::Vacuous(vacuity), system));
            }
            Err(refusal) => {
                return Err(R::Timed(
                    fsl_eval::simulation::model::TimedSubjectRefusal::NotSimulated(refusal),
                ))
            }
        },
    };
    let max_states = u64::try_from(method.limits.limits.max_states).unwrap_or(u64::MAX);
    let max_transitions = u64::try_from(method.limits.limits.max_transitions).unwrap_or(u64::MAX);
    update_accounting(accounting, |record| {
        record.set_method(
            fsl_replay_base::outcome::accounting::AccountingMethod::Exploration,
            None,
        )?;
        record.set_limit("max_states", max_states)?;
        record.set_limit("max_transitions", max_transitions)?;
        record.set_limit(
            fsl_replay_base::result::terminal_data::ModelCheckLimit::MaxCandidates.as_str(),
            request.limits.expansion.max_candidates,
        )
    });
    let explored = super::digital_graph_execution_search::explore(
        fingerprint,
        spill_memory_ceiling_bytes,
        &timed,
        (max_states, max_transitions),
        ctx,
        accounting,
    )?;
    if claim.occurrence().is_none() {
        return Err(R::Invariant);
    }
    let stats = RunStats {
        product_states: u64::try_from(explored.nodes.len()).unwrap_or(u64::MAX),
        product_edges: u64::try_from(explored.edges.len()).unwrap_or(u64::MAX),
        ..RunStats::default()
    };
    let mut first = None;
    let instance_count = instances.len();
    let mut stage_limits = Some(stage_limits);
    for (position, instance) in instances.into_iter().enumerate() {
        let over = match (claim.over(), instance.as_ref()) {
            (None, None) => None,
            (Some(parameter), Some(instance)) => Some(
                system
                    .written_reference(
                        parameter.object().clone(),
                        instance,
                        ctx.bounds(),
                        ctx.builder(),
                    )
                    .map_err(R::Stopped)?
                    .map_err(|_| R::Invariant)?,
            ),
            _ => return Err(R::Invariant),
        };
        let (source, target) = match claim.form().view() {
            StateGraphFormView::Possible { target } => (None, target),
            StateGraphFormView::AlwaysPossible { from, target } => (Some(from), target),
            StateGraphFormView::UniquePath { from, to } => (Some(from), to),
        };
        let (target_values, mut undefined) = digital_predicate_values(
            &system,
            &explored.nodes,
            target,
            PredicateRole::Target,
            over.as_ref(),
            ctx,
        )?;
        let source_values = match source {
            Some(source) => {
                let (values, mut found) = digital_predicate_values(
                    &system,
                    &explored.nodes,
                    source,
                    PredicateRole::From,
                    over.as_ref(),
                    ctx,
                )?;
                undefined.append(&mut found);
                Some(values)
            }
            None => None,
        };
        let decision = match claim.form().view() {
            StateGraphFormView::Possible { .. } => {
                digital_possible_paths(&explored, &target_values)
            }
            StateGraphFormView::AlwaysPossible { .. } => digital_always_possible_failure(
                &explored,
                source_values.as_deref().unwrap_or(&[]),
                &target_values,
            ),
            StateGraphFormView::UniquePath { .. } => digital_unique_path_failure(
                &explored,
                source_values.as_deref().unwrap_or(&[]),
                &target_values,
            ),
        };
        for found in &explored.undefined {
            let state_key = model_state_key(&system, explored.nodes[found.node].discrete(), ctx)?;
            undefined.push((
                found.node,
                graph::GraphUndefined {
                    predicate: None,
                    transition: found.reading.transition.clone(),
                    state_key,
                    locus: found.reading.location.clone(),
                    cause: found.reading.cause.clone().ok_or(R::Invariant)?,
                },
            ));
        }
        if let Some(constraint) = constraint {
            undefined.extend(digital_constraint_undefined(
                &system,
                &explored.nodes,
                constraint,
                ctx,
            )?);
        }
        let decision = prefer_digital_undefined(&explored, decision, undefined);
        let held = matches!(decision, DigitalDecision::Holds(_));
        if held && !matches!(claim.form().view(), StateGraphFormView::Possible { .. }) {
            if first.is_none() {
                first = Some((None, over));
            }
            continue;
        }
        let evidence = digital_evidence(&timed, &explored, &decision, instance.as_ref(), ctx)?;
        let stages = if !held || position + 1 == instance_count {
            stage_limits.take().ok_or(R::Invariant)?
        } else {
            stage_limits.as_ref().ok_or(R::Invariant)?.clone()
        };
        let candidate = digital_evidence(&timed, &explored, &decision, instance.as_ref(), ctx)?;
        let data = prepare_replay(&candidate, stages).map_err(R::Replay)?;
        if !held {
            drop(timed);
            return Ok((
                DigitalGraphExecution::Candidate {
                    evidence: Box::new(evidence),
                    candidate: Box::new(candidate),
                    over,
                    stats,
                    replay: Box::new(data),
                },
                system,
            ));
        }
        let subject = request
            .replay_subject(ctx.bounds(), ctx.builder())
            .map_err(R::Stopped)?;
        let occurrence = claim.occurrence().ok_or(R::Invariant)?;
        let replayed = data
            .check(
                crate::graph_settlement_replay::GraphReplaySelection {
                    selected: &subject,
                    instance: None,
                    claim: occurrence,
                    reading: Some(reading),
                },
                method.limits,
                ctx,
                output,
            )
            .map_err(|failure| R::Replay(Box::new(failure)))?;
        if !matches!(
            replayed.settlement,
            fsl_replay_base::result::replay_values::GraphReplaySettlement::Reproduced
        ) {
            return Err(R::Replay(Box::new(ReplayRefusal::Fault(
                filament_semantic_value::catalog::InternalFault::new(
                    "analyze",
                    "graph-evidence-reproduced",
                ),
            ))));
        }
        if first.is_none() {
            first = Some((Some(evidence), over));
        }
    }
    let (evidence, over) = first.ok_or(R::Invariant)?;
    drop(timed);
    Ok((
        DigitalGraphExecution::Holds(Box::new(DigitalGraphHolding {
            request,
            reading,
            evidence,
            over,
            stats,
            fingerprint: fingerprint.and_then(|options| {
                accounting
                    .as_ref()
                    .ok()
                    .and_then(|record| record.fingerprint())
                    .map(|count| {
                        (
                            options.bits.get(),
                            options.seed.bytes(),
                            fsl_replay_base::outcome::accounting::FingerprintAccounting::key_inputs(
                                count,
                            ),
                        )
                    })
            }),
        })),
        system,
    ))
}

/// The search and decision settings of one digital execution.
pub struct DigitalGraphOptions<'c> {
    /// Native inexact exploration settings.
    pub fingerprint: Option<fsl_replay_base::model_check::fingerprint::FingerprintOptions>,
    /// The configured resident-store ceiling.
    pub spill_memory_ceiling_bytes: Option<u64>,
    /// The selected state constraint, when the method has one.
    pub constraint: Option<&'c str>,
    /// The replay stage limits of the candidate's replay.
    pub stage_limits: std::collections::BTreeMap<String, u64>,
}

/// The evidence of `decision` for `instance`: built anew for each holder,
/// since evidence has no copy.
fn digital_evidence(
    timed: &TimedSystem<'_, '_>,
    explored: &DigitalStateGraph,
    decision: &DigitalDecision,
    instance: Option<&fsl_eval::model_subject::ModelInstance>,
    ctx: &mut EvalContext<'_>,
) -> Result<graph::GraphEvidence, DigitalGraphExecutionRefusal> {
    use DigitalGraphExecutionRefusal as R;
    let over_instances = instance.into_iter().cloned().collect();
    Ok(match decision {
        DigitalDecision::Holds(paths) => graph::GraphEvidence::Witness {
            paths: paths
                .iter()
                .map(|(initial, edges)| {
                    digital_model_path(timed, explored, *initial, edges, ctx).map(|path| {
                        (
                            graph::WitnessPath::Path(path),
                            graph::WitnessSource::Explored,
                        )
                    })
                })
                .collect::<Result<_, _>>()?,
            over: over_instances,
        },
        DigitalDecision::Trap { initial, stem } => graph::GraphEvidence::Trap {
            stem: digital_model_path(timed, explored, *initial, stem, ctx)?,
            closure: graph::TrapClosure::StateGraph,
            over: over_instances,
        },
        DigitalDecision::PathPair {
            initial,
            stem,
            first,
            second,
        } => graph::GraphEvidence::PathPair {
            stem: digital_model_path(timed, explored, *initial, stem, ctx)?,
            first: digital_model_steps(timed, explored, first, ctx)?,
            second: digital_model_steps(timed, explored, second, ctx)?,
            over: over_instances,
        },
        DigitalDecision::Undefined {
            initial,
            stem,
            node,
            reading,
        } => {
            let stem = digital_model_path(timed, explored, *initial, stem, ctx)?;
            let mut reading = reading.clone();
            reading.state_key = match stem.steps.last() {
                Some(last) => last.post_state.clone(),
                None => {
                    let initials = timed.initial(ctx).map_err(R::Construction)?;
                    let first = initials
                        .get(usize::try_from(stem.initial).map_err(|_| R::Invariant)?)
                        .ok_or(R::Invariant)?;
                    timed_state_key(timed, first, ctx)?
                }
            };
            if timed_state_key(timed, &explored.nodes[*node], ctx)? != reading.state_key {
                return Err(R::Invariant);
            }
            graph::GraphEvidence::Undefined {
                stem,
                undefined: reading,
                over: over_instances,
            }
        }
    })
}

/// The canonical key of a timed state; a kernel stop is carried and an
/// encoding failure breaks the established invariant.
fn timed_state_key(
    timed: &TimedSystem<'_, '_>,
    state: &TimedState,
    ctx: &EvalContext<'_>,
) -> Result<fsl_eval::simulation::StateKey, DigitalGraphExecutionRefusal> {
    timed.state_key(state, ctx).map_err(|error| match error {
        fsl_eval::simulation::model::ModelKeyError::Stopped(stop) => {
            DigitalGraphExecutionRefusal::Stopped(stop)
        }
        _ => DigitalGraphExecutionRefusal::Invariant,
    })
}

/// The canonical key of a discrete model state, as [`timed_state_key`].
fn model_state_key(
    system: &ModelSystem<'_>,
    state: &fsl_eval::simulation::model::ModelSimState,
    ctx: &EvalContext<'_>,
) -> Result<fsl_eval::simulation::StateKey, DigitalGraphExecutionRefusal> {
    system
        .state_key(
            state,
            filament_semantic_value::identity_limits::IdentityLimits::default(),
            ctx,
        )
        .map(|(_, key)| key)
        .map_err(|error| match error {
            fsl_eval::simulation::StateKeyError::Stopped(stop) => {
                DigitalGraphExecutionRefusal::Stopped(stop)
            }
            fsl_eval::simulation::StateKeyError::Encoding(_) => {
                DigitalGraphExecutionRefusal::Invariant
            }
        })
}

/// A predicate or constraint reading that did not complete: a kernel stop
/// is carried, any other stop breaks the established invariant.
fn expansion_refusal(stop: fsl_eval::simulation::ExpansionStop) -> DigitalGraphExecutionRefusal {
    match stop.into_kernel_stop() {
        Ok(stop) => DigitalGraphExecutionRefusal::Stopped(stop),
        Err(_) => DigitalGraphExecutionRefusal::Invariant,
    }
}

pub(super) fn update_accounting(
    accounting: &mut Result<
        fsl_replay_base::outcome::accounting::ItemAccounting,
        fsl_replay_base::outcome::accounting::AccountingError,
    >,
    update: impl FnOnce(
        &mut fsl_replay_base::outcome::accounting::ItemAccounting,
    ) -> Result<(), fsl_replay_base::outcome::accounting::AccountingError>,
) {
    if let Ok(record) = accounting {
        if let Err(failure) = update(record) {
            *accounting = Err(failure);
        }
    }
}

type DigitalPredicateValues = (Vec<bool>, Vec<(usize, graph::GraphUndefined)>);

/// EN-6's timed state-graph route. The zone certificate is checked by the
/// qualified core before this result is reported; a refutation is accepted
/// only when that checker re-derives the form's failed condition.
#[implements("FR-852-AC-12", "FR-852-AC-20", "FR-852-AC-28")]
fn digital_predicate_values(
    system: &ModelSystem<'_>,
    nodes: &[TimedState],
    predicate: &filament_checked::model::state_graph::CheckedStatePredicate,
    role: PredicateRole,
    over: Option<&ObjectReference>,
    ctx: &mut EvalContext<'_>,
) -> Result<DigitalPredicateValues, DigitalGraphExecutionRefusal> {
    use DigitalGraphExecutionRefusal as R;
    if predicate.is_constant_true() {
        return Ok((vec![true; nodes.len()], Vec::new()));
    }
    let body = predicate.predicate_body().ok_or(R::Invariant)?;
    let mut values = Vec::with_capacity(nodes.len());
    let mut undefined = Vec::new();
    for (index, node) in nodes.iter().enumerate() {
        let readings = system
            .state_predicates(node.discrete(), &[(body, over)], ctx)
            .map_err(expansion_refusal)?;
        match readings.as_slice() {
            [fsl_eval::simulation::model::PredicateReading::True] => values.push(true),
            [fsl_eval::simulation::model::PredicateReading::False] => values.push(false),
            [fsl_eval::simulation::model::PredicateReading::Undefined { cause, location }] => {
                let state_key = model_state_key(system, node.discrete(), ctx)?;
                undefined.push((
                    index,
                    graph::GraphUndefined {
                        predicate: Some(role),
                        transition: None,
                        state_key,
                        locus: location.clone(),
                        cause: cause.clone(),
                    },
                ));
                values.push(false);
            }
            _ => return Err(R::Invariant),
        }
    }
    Ok((values, undefined))
}

#[implements("FR-852-AC-15", "FR-852-AC-23", "FR-852-AC-31")]
fn digital_constraint_undefined(
    system: &ModelSystem<'_>,
    nodes: &[TimedState],
    constraint: &str,
    ctx: &mut EvalContext<'_>,
) -> Result<Vec<(usize, graph::GraphUndefined)>, DigitalGraphExecutionRefusal> {
    let mut undefined = Vec::new();
    for (node, timed) in nodes.iter().enumerate() {
        let value = system
            .constraint_value(timed.discrete(), constraint, ctx)
            .map_err(expansion_refusal)?;
        let fsl_eval::simulation::ConstraintValue::Undefined { cause, .. } = value else {
            continue;
        };
        let state_key = model_state_key(system, timed.discrete(), ctx)?;
        let locus = system
            .state_clause_locus(constraint, ctx)
            .map_err(DigitalGraphExecutionRefusal::Stopped)?;
        undefined.push((
            node,
            graph::GraphUndefined {
                predicate: None,
                transition: None,
                state_key,
                locus,
                cause,
            },
        ));
    }
    Ok(undefined)
}

fn digital_path_to(
    graph: &DigitalStateGraph,
    initial: usize,
    target: &[bool],
) -> Option<Vec<usize>> {
    let mut parent = vec![None; graph.nodes.len()];
    let mut seen = vec![false; graph.nodes.len()];
    *seen.get_mut(initial)? = true;
    if target.get(initial).copied().unwrap_or(false) {
        return Some(Vec::new());
    }
    let mut queue = std::collections::VecDeque::from([initial]);
    while let Some(node) = queue.pop_front() {
        for (edge_index, edge) in graph
            .edges
            .iter()
            .enumerate()
            .filter(|(_, edge)| edge.from == node)
        {
            if seen.get(edge.to).copied().unwrap_or(true) {
                continue;
            }
            seen[edge.to] = true;
            parent[edge.to] = Some((node, edge_index));
            if target.get(edge.to).copied().unwrap_or(false) {
                let mut path = Vec::new();
                let mut at = edge.to;
                while at != initial {
                    let (previous, edge) = parent.get(at).copied().flatten()?;
                    path.push(edge);
                    at = previous;
                }
                path.reverse();
                return Some(path);
            }
            queue.push_back(edge.to);
        }
    }
    None
}

enum DigitalDecision {
    Holds(Vec<(usize, Vec<usize>)>),
    Trap {
        initial: usize,
        stem: Vec<usize>,
    },
    PathPair {
        initial: usize,
        stem: Vec<usize>,
        first: Vec<usize>,
        second: Vec<usize>,
    },
    Undefined {
        initial: usize,
        stem: Vec<usize>,
        node: usize,
        reading: graph::GraphUndefined,
    },
}

#[implements("FR-852-AC-13", "FR-852-AC-21", "FR-852-AC-29")]
fn prefer_digital_undefined(
    graph: &DigitalStateGraph,
    decision: DigitalDecision,
    candidates: Vec<(usize, graph::GraphUndefined)>,
) -> DigitalDecision {
    let mut candidates = candidates;
    let Some((undefined_node, reading)) = candidates.drain(..).min_by_key(|(node, _)| *node) else {
        return decision;
    };
    let prior = match &decision {
        DigitalDecision::Holds(_) => false,
        DigitalDecision::Trap { initial, stem }
        | DigitalDecision::PathPair { initial, stem, .. } => {
            let start = graph.initials.get(*initial).copied();
            let end = stem
                .last()
                .and_then(|edge| graph.edges.get(*edge))
                .map(|edge| edge.to)
                .or(start);
            end.is_some_and(|node| node < undefined_node)
        }
        DigitalDecision::Undefined { .. } => true,
    };
    if prior {
        return decision;
    }
    let Some((initial, stem)) = digital_stem_to(graph, undefined_node) else {
        return decision;
    };
    DigitalDecision::Undefined {
        initial,
        stem,
        node: undefined_node,
        reading,
    }
}

fn digital_possible_paths(graph: &DigitalStateGraph, target: &[bool]) -> DigitalDecision {
    let mut paths = Vec::new();
    for (initial, &node) in graph.initials.iter().enumerate() {
        let Some(path) = digital_path_to(graph, node, target) else {
            return DigitalDecision::Trap {
                initial,
                stem: Vec::new(),
            };
        };
        paths.push((initial, path));
    }
    DigitalDecision::Holds(paths)
}

fn digital_always_possible_failure(
    graph: &DigitalStateGraph,
    source: &[bool],
    target: &[bool],
) -> DigitalDecision {
    let reaches_target = digital_predecessors_of(graph, target);
    for (node, (&is_source, &can_reach)) in source.iter().zip(&reaches_target).enumerate() {
        if is_source && !can_reach {
            return digital_stem_to(graph, node)
                .map_or(DigitalDecision::Holds(Vec::new()), |(initial, stem)| {
                    DigitalDecision::Trap { initial, stem }
                });
        }
    }
    DigitalDecision::Holds(Vec::new())
}

fn digital_unique_path_failure(
    graph: &DigitalStateGraph,
    source: &[bool],
    target: &[bool],
) -> DigitalDecision {
    for node in source
        .iter()
        .copied()
        .enumerate()
        .filter_map(|(node, yes)| yes.then_some(node))
    {
        let dfa = digital_determinize(graph, node, target);
        let words = digital_first_accepted_words(&dfa);
        if words.len() != 1 {
            let Some((initial, stem)) = digital_stem_to(graph, node) else {
                return DigitalDecision::Holds(Vec::new());
            };
            return match words.as_slice() {
                [first, second, ..] => match (
                    digital_path_for_word(graph, node, first, target),
                    digital_path_for_word(graph, node, second, target),
                ) {
                    (Some(first), Some(second)) => DigitalDecision::PathPair {
                        initial,
                        stem,
                        first,
                        second,
                    },
                    _ => DigitalDecision::Holds(Vec::new()),
                },
                _ => DigitalDecision::Trap { initial, stem },
            };
        }
    }
    DigitalDecision::Holds(Vec::new())
}

struct DigitalDfa {
    transitions: Vec<
        Vec<(
            filament_semantic_value::model_transition::ModelTransition,
            usize,
        )>,
    >,
    accepting: Vec<bool>,
}

fn digital_determinize(graph: &DigitalStateGraph, start: usize, target: &[bool]) -> DigitalDfa {
    let mut subsets = vec![digital_epsilon_closure(graph, vec![start])];
    let mut transitions = vec![Vec::new()];
    let mut accepting = vec![false];
    let mut at = 0;
    while at < subsets.len() {
        let subset = subsets[at].clone();
        let mut symbols: Vec<(
            filament_semantic_value::model_transition::ModelTransition,
            Vec<usize>,
        )> = Vec::new();
        for node in subset {
            accepting[at] |= target.get(node).copied().unwrap_or(false);
            for edge in graph.edges.iter().filter(|edge| edge.from == node) {
                let Some(symbol) = &edge.transition else {
                    continue;
                };
                if let Some((_, destinations)) = symbols.iter_mut().find(|(old, _)| old == symbol) {
                    destinations.push(edge.to);
                } else {
                    symbols.push((symbol.clone(), vec![edge.to]));
                }
            }
        }
        for (symbol, destinations) in symbols {
            let next = digital_epsilon_closure(graph, destinations);
            let target_state = subsets
                .iter()
                .position(|old| *old == next)
                .unwrap_or_else(|| {
                    let index = subsets.len();
                    subsets.push(next);
                    transitions.push(Vec::new());
                    accepting.push(false);
                    index
                });
            transitions[at].push((symbol, target_state));
        }
        at += 1;
    }
    DigitalDfa {
        transitions,
        accepting,
    }
}

fn digital_epsilon_closure(graph: &DigitalStateGraph, starts: Vec<usize>) -> Vec<usize> {
    let mut seen = vec![false; graph.nodes.len()];
    let mut queue = std::collections::VecDeque::new();
    for start in starts {
        if let Some(mark) = seen.get_mut(start) {
            if !*mark {
                *mark = true;
                queue.push_back(start);
            }
        }
    }
    while let Some(node) = queue.pop_front() {
        for edge in graph
            .edges
            .iter()
            .filter(|edge| edge.from == node && edge.transition.is_none())
        {
            if let Some(mark) = seen.get_mut(edge.to) {
                if !*mark {
                    *mark = true;
                    queue.push_back(edge.to);
                }
            }
        }
    }
    seen.iter()
        .enumerate()
        .filter_map(|(node, yes)| yes.then_some(node))
        .collect()
}

fn digital_first_accepted_words(
    dfa: &DigitalDfa,
) -> Vec<Vec<filament_semantic_value::model_transition::ModelTransition>> {
    let mut can_accept = dfa.accepting.clone();
    loop {
        let mut changed = false;
        for (from, outgoing) in dfa.transitions.iter().enumerate() {
            if !can_accept[from] && outgoing.iter().any(|(_, to)| can_accept[*to]) {
                can_accept[from] = true;
                changed = true;
            }
        }
        if !changed {
            break;
        }
    }
    let max_len = dfa.transitions.len().saturating_mul(2).saturating_add(2);
    let mut queue = std::collections::VecDeque::from([(0_usize, Vec::new())]);
    let mut words = Vec::new();
    while let Some((state, word)) = queue.pop_front() {
        if dfa.accepting[state] {
            words.push(word.clone());
            if words.len() == 2 {
                break;
            }
        }
        if word.len() >= max_len {
            continue;
        }
        for (symbol, next_state) in &dfa.transitions[state] {
            if can_accept[*next_state] {
                let mut next = word.clone();
                next.push(symbol.clone());
                queue.push_back((*next_state, next));
            }
        }
    }
    words
}

fn digital_path_for_word(
    graph: &DigitalStateGraph,
    start: usize,
    word: &[filament_semantic_value::model_transition::ModelTransition],
    target: &[bool],
) -> Option<Vec<usize>> {
    let mut seen = vec![vec![false; word.len() + 1]; graph.nodes.len()];
    seen.get_mut(start)?.get_mut(0).map(|value| *value = true)?;
    let mut paths = std::collections::VecDeque::from([(start, 0_usize, Vec::new())]);
    while let Some((node, at, path)) = paths.pop_front() {
        if at == word.len() && target.get(node).copied().unwrap_or(false) {
            return Some(path);
        }
        for (edge_index, edge) in graph
            .edges
            .iter()
            .enumerate()
            .filter(|(_, edge)| edge.from == node)
        {
            let next_at = match &edge.transition {
                None => at,
                Some(symbol) if word.get(at) == Some(symbol) => at + 1,
                Some(_) => continue,
            };
            if seen.get(edge.to)?.get(next_at).copied()? {
                continue;
            }
            seen[edge.to][next_at] = true;
            let mut next_path = path.clone();
            next_path.push(edge_index);
            paths.push_back((edge.to, next_at, next_path));
        }
    }
    None
}

fn digital_predecessors_of(graph: &DigitalStateGraph, target: &[bool]) -> Vec<bool> {
    let mut reaches = target.to_vec();
    let mut queue: std::collections::VecDeque<usize> = reaches
        .iter()
        .enumerate()
        .filter_map(|(index, yes)| yes.then_some(index))
        .collect();
    while let Some(node) = queue.pop_front() {
        for edge in graph.edges.iter().filter(|edge| edge.to == node) {
            if let Some(mark) = reaches.get_mut(edge.from) {
                if !*mark {
                    *mark = true;
                    queue.push_back(edge.from);
                }
            }
        }
    }
    reaches
}

fn digital_stem_to(graph: &DigitalStateGraph, target: usize) -> Option<(usize, Vec<usize>)> {
    for (initial, &start) in graph.initials.iter().enumerate() {
        let mut parent = vec![None; graph.nodes.len()];
        let mut seen = vec![false; graph.nodes.len()];
        *seen.get_mut(start)? = true;
        let mut queue = std::collections::VecDeque::from([start]);
        while let Some(node) = queue.pop_front() {
            if node == target {
                let mut path = Vec::new();
                let mut at = target;
                while at != start {
                    let (previous, edge) = parent.get(at).copied().flatten()?;
                    path.push(edge);
                    at = previous;
                }
                path.reverse();
                return Some((initial, path));
            }
            for (edge_index, edge) in graph
                .edges
                .iter()
                .enumerate()
                .filter(|(_, edge)| edge.from == node)
            {
                if !seen.get(edge.to).copied().unwrap_or(true) {
                    seen[edge.to] = true;
                    parent[edge.to] = Some((node, edge_index));
                    queue.push_back(edge.to);
                }
            }
        }
    }
    None
}

fn digital_model_path(
    timed: &TimedSystem<'_, '_>,
    graph: &DigitalStateGraph,
    initial: usize,
    edges: &[usize],
    ctx: &EvalContext<'_>,
) -> Result<graph::ModelPath, DigitalGraphExecutionRefusal> {
    Ok(graph::ModelPath {
        initial: u32::try_from(initial).map_err(|_| DigitalGraphExecutionRefusal::Invariant)?,
        steps: digital_model_steps(timed, graph, edges, ctx)?,
    })
}

fn digital_model_steps(
    timed: &TimedSystem<'_, '_>,
    graph: &DigitalStateGraph,
    edges: &[usize],
    ctx: &EvalContext<'_>,
) -> Result<
    Vec<fsl_replay_base::model_check::counterexample::ModelStep>,
    DigitalGraphExecutionRefusal,
> {
    use DigitalGraphExecutionRefusal as R;
    let numbers = Numbers::under(ctx.bounds(), ctx.builder());
    let zero = || numbers.whole(&filament_exact::Integer::zero());
    let mut delay = zero().map_err(R::Stopped)?;
    let mut steps = Vec::new();
    for &index in edges {
        let edge = graph.edges.get(index).ok_or(R::Invariant)?;
        let Some(transition) = edge.transition.as_ref() else {
            delay = numbers.add(&delay, &graph.unit).map_err(R::Stopped)?;
            continue;
        };
        let post_state =
            timed_state_key(timed, graph.nodes.get(edge.to).ok_or(R::Invariant)?, ctx)?;
        steps.push(fsl_replay_base::model_check::counterexample::ModelStep {
            transition: transition.clone(),
            post_state,
            delay: Some(std::mem::replace(&mut delay, zero().map_err(R::Stopped)?)),
        });
    }
    Ok(steps)
}
