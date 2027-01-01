// SPDX-License-Identifier: AGPL-3.0-or-later
//! FSL FR-179: explicit-state checking of a relation over reachable model
//! transitions. Each execution ranges over the reachable edges of its named
//! operation; the tuple product is enumerated in execution and edge order.

use filament_checked::model::hyper::CheckedModelRelation;
use filament_exact::Stop;
use filament_semantic_value::catalog::{Category, InternalFault};
use filament_semantic_value::identity_limits::IdentityLimits;
use filament_semantic_value::model_transition::ModelTransition;
use fsl_eval::context::EvalContext;
use fsl_eval::model_subject::ModelSubject;
use fsl_eval::simulation::model::{
    check_model_bounds, ClauseOutcome, ModelEvaluator, ModelFinding, ModelKey,
    ModelRelationDescriptor, ModelRelationTransition as RelationTransition, ModelRelationTuple,
    ModelSimState, ModelSystem,
};
use fsl_eval::simulation::{
    Expansion, ExpansionFailure, InitialStream, Outcome, StateKey, StateKeyError, SymmetryGroup,
    TransitionSystem,
};
use fsl_foundation::stop_record::{StopNeeded, StopRecord, StopUnit};
use fsl_package::CheckedPackage;
use fsl_replay_base::model_check::counterexample::ModelStep;
use fsl_replay_base::model_check::hyper_counterexample::{
    HyperCounterexample, HyperCounterexampleKind, HyperLocus, HyperStep, HyperTrace, HyperUndefined,
};
use fsl_replay_base::outcome::accounting::{AccountingError, ItemAccounting};
use fsl_replay_base::result::terminal_data::ModelCheckLimit;

use ix_trace_rs::implements;
use std::collections::BTreeMap;

use super::check::{not_simulated, stopped_refusal, BOUND_POSITIONS};
use super::graph::{
    model_restore_error, retain_reduced_admitting_with_accounting, ReconstructionError, Reduction,
    RetainConfig, RetainedEdge, RetainedGraph, RetainedTransitionSystem, StateRebuildError,
};
use crate::model_check::exec;
use crate::model_check::refusal::ModelCheckRefusal;

type RelationGraph = RetainedGraph<ModelSimState, RelationTransition, ModelFinding, Vec<u8>>;

#[implements("FR-621-AC-37")]
fn operation_name(
    operation: &filament_checked::model::operation::OperationKey,
) -> Result<String, ModelRelationRefusal> {
    fsl_semantics::model::operation::operation_text(operation).map_err(|_| {
        ModelRelationRefusal::Fault(InternalFault::new(
            "EN-1",
            "operation-identity-encoding-failed",
        ))
    })
}

/// Model expansion with result-aware transition identities for relation checks.
struct RelationSystem<'s, 'a> {
    system: &'s ModelSystem<'a>,
}

impl TransitionSystem for RelationSystem<'_, '_> {
    type State = ModelSimState;
    type TransitionId = RelationTransition;
    type Key = ModelKey;
    type Finding = ModelFinding;

    type InitialError = ExpansionFailure;

    fn same_successor_payload(&self, left: &ModelSimState, right: &ModelSimState) -> bool {
        self.system.same_successor_payload(left, right)
    }

    fn initial_iter(&self) -> impl InitialStream<Self::State, Self::InitialError> + '_ {
        self.system.generated_initial()
    }

    fn key(&self, state: &Self::State) -> Self::Key {
        self.system.key(state)
    }

    fn successors(
        &self,
        state: &Self::State,
        ctx: &mut EvalContext<'_>,
    ) -> Result<Expansion<Self::TransitionId, Self::State, Self::Finding>, ExpansionFailure> {
        self.system.relation_successors(state, ctx)
    }
}

impl RetainedTransitionSystem for RelationSystem<'_, '_> {
    type Reconstruction = Vec<u8>;

    fn reconstruction(
        &self,
        state: &Self::State,
        _ctx: &EvalContext<'_>,
    ) -> Result<Self::Reconstruction, ReconstructionError> {
        Ok(filament_canonical::to_vec(
            &self.system.key(state),
            filament_canonical::Limits::new(IdentityLimits::default().input_bytes),
        )?)
    }

    fn restore(
        &self,
        reconstruction: &Self::Reconstruction,
        ctx: &EvalContext<'_>,
    ) -> Result<Self::State, StateRebuildError> {
        self.system
            .restore_state_key_for_reconstruction(reconstruction, IdentityLimits::default(), ctx)
            .map_err(model_restore_error)
    }
}

/// Why reading a retained state or its key did not complete: a broken
/// invariant, or the route's kernel stop carried as it is.
enum Fail {
    Fault(InternalFault),
    Stop(StopRecord),
}

impl From<Stop> for Fail {
    fn from(stop: Stop) -> Self {
        match ExpansionFailure::from_stop(stop) {
            ExpansionFailure::Stopped(record) => Self::Stop(record),
            ExpansionFailure::Allocation { .. }
            | ExpansionFailure::Fault(_)
            | ExpansionFailure::NativePredicateProvider(_) => {
                Self::Fault(InternalFault::new("S6a", "relation-stop-is-a-stop"))
            }
        }
    }
}

impl From<StopRecord> for Fail {
    fn from(stop: StopRecord) -> Self {
        Self::Stop(stop)
    }
}

impl Fail {
    fn rebuild(error: StateRebuildError, invariant: &'static str) -> Self {
        match error {
            StateRebuildError::Expansion(stop) => Self::expansion(stop, invariant),
            _ => Self::Fault(InternalFault::new("S6a", invariant)),
        }
    }

    fn expansion(stop: ExpansionFailure, invariant: &'static str) -> Self {
        match stop {
            ExpansionFailure::Stopped(record) => Self::Stop(record),
            ExpansionFailure::Allocation { .. }
            | ExpansionFailure::Fault(_)
            | ExpansionFailure::NativePredicateProvider(_) => {
                Self::Fault(InternalFault::new("S6a", invariant))
            }
        }
    }

    fn key(error: StateKeyError, invariant: &'static str) -> Self {
        match error {
            StateKeyError::Stopped(stop) => Self::Stop(stop),
            StateKeyError::NotAStop(stop) => {
                Self::expansion(super::liveness::non_stop_expansion(stop), invariant)
            }
            StateKeyError::Encoding(_) => Self::Fault(InternalFault::new("S6a", invariant)),
        }
    }

    /// The outcome or refusal this failure settles: a bound or an
    /// interruption of the route is the check's stop, never a verdict.
    fn settle(
        self,
        stats: ModelRelationStats,
        ctx: &EvalContext<'_>,
    ) -> Result<ModelRelationOutcome, ModelRelationRefusal> {
        match self {
            Self::Fault(fault) => Err(ModelRelationRefusal::Fault(fault)),
            Self::Stop(record) => Ok(stopped(record, stats)),
        }
    }
}

/// The stopped outcome of a route stop record, naming the search limit it
/// reached when it reached one.
fn stopped(record: StopRecord, stats: ModelRelationStats) -> ModelRelationOutcome {
    ModelRelationOutcome::Stopped {
        count: None,
        stop: record,
        stats,
    }
}

/// Inputs to EN-1's explicit-state model-relation checker (FR-179).
pub struct ModelRelationCheckRequest<'a> {
    /// The checked relation.
    pub relation: &'a CheckedModelRelation,
    /// The checked package whose body the relation evaluates.
    pub package: &'a CheckedPackage,
    /// One subject per distinct used relation alias, in model declaration order.
    pub subjects: Vec<ModelSubject<'a>>,
    /// FR-126's graph budgets and FR-184's relation tuple budget.
    pub limits: fsl_replay_base::limits::model_check_limits::ModelCheckLimits,
    /// Opt-in inexact identity for each subject search (FR-126-AC-33).
    pub fingerprint: Option<super::FingerprintOptions>,
    /// Positive resident frontier and seen-set ceiling.
    pub spill_memory_ceiling_bytes: Option<u64>,
    /// Optional per-subject breadth-first search horizon.
    pub max_depth: Option<usize>,
}

/// Source-free inputs to the same EN-1 relation engine.
pub struct ModelRelationInput<'a> {
    /// The admitted claim's execution facts.
    pub relation: &'a ModelRelationDescriptor,
    /// The evaluator that owns that claim occurrence.
    pub evaluator: &'a dyn ModelEvaluator,
    /// One subject for each alias in declaration order.
    pub subjects: Vec<ModelSubject<'a>>,
    /// Graph and tuple budgets.
    pub limits: fsl_replay_base::limits::model_check_limits::ModelCheckLimits,
    /// Opt-in inexact identity for each subject search (FR-126-AC-33).
    pub fingerprint: Option<super::FingerprintOptions>,
    /// Positive resident frontier and seen-set ceiling.
    pub spill_memory_ceiling_bytes: Option<u64>,
    /// Optional per-subject breadth-first search horizon.
    pub max_depth: Option<usize>,
}

/// Counts for one relation check.
#[derive(Clone, Copy, Debug, Default, Eq, PartialEq)]
pub struct ModelRelationStats {
    /// The sum of states retained for the executions' subjects.
    pub states: u64,
    /// The sum of edges retained for the executions' subjects.
    pub transitions: u64,
    /// The number of transition tuples evaluated.
    pub relation_tuples: u64,
}

/// Result of FR-179's reachable-transition relation check.
#[derive(Debug, Eq, PartialEq)]
pub enum ModelRelationOutcome {
    /// Every tuple in the product of reachable transition sets satisfied the
    /// relation body.
    Holds {
        /// Independently checkable reachable subject closures.
        certificate: fsl_replay_base::model_check::outcome::ProductClosureCertificate,
        /// Search counts.
        stats: ModelRelationStats,
    },
    /// Every reachable transition tuple satisfied the relation without a closure certificate.
    HoldsUnchecked {
        /// Search counts.
        stats: ModelRelationStats,
    },
    /// Every tuple in a fingerprinted relation search closed without decisive
    /// evidence; FR-126 forbids settling this inexact result as a proof.
    FingerprintComplete {
        /// Selected fingerprint width in bits.
        fingerprint_bits: u8,
        /// Exact run seed.
        fingerprint_seed: [u8; 32],
        /// Canonical key input occurrences across all subject graphs.
        fingerprint_key_inputs: u64,
        /// Search counts.
        stats: ModelRelationStats,
    },
    /// The first canonical tuple on which the relation body was false.
    Refuted {
        /// FR-183's replayable `step-tuple` evidence.
        counterexample: Box<HyperCounterexample>,
        /// Search counts.
        stats: ModelRelationStats,
    },
    /// A subject reached its requested depth horizon before closure.
    BoundReached {
        /// The requested horizon.
        depth: u64,
        /// Search counts.
        stats: ModelRelationStats,
    },
    /// A relation body evaluation did not yield a Boolean.
    Undecided {
        /// Search counts.
        stats: ModelRelationStats,
    },
    /// A graph or tuple budget, a value, storage or live-frame bound, or an
    /// interruption stopped the check: never a verdict.
    Stopped {
        /// Number of tuples at the tuple budget, when applicable.
        count: Option<u64>,
        /// The typed stop record.
        stop: StopRecord,
        /// Search counts.
        stats: ModelRelationStats,
    },
}

/// A relation request that cannot name a checked model for an execution.
#[derive(Debug, thiserror::Error)]
pub enum ModelRelationRefusal {
    /// EN-1 requires one subject per checked execution.
    #[error("the relation has {expected} executions and the request supplies {found} subjects")]
    SubjectCount {
        /// Number of checked executions.
        expected: usize,
        /// Number of supplied subjects.
        found: usize,
    },
    /// The subject's selected model differs from the checked execution alias.
    #[error(
        "execution `{execution}` requires model `{expected}`, but its subject selects `{found}`"
    )]
    SubjectAlias {
        /// Execution variable.
        execution: String,
        /// Checked alias.
        expected: String,
        /// Selected alias.
        found: String,
    },
    /// Subject admission or finite-domain classification failed.
    #[error(transparent)]
    Model(#[from] ModelCheckRefusal),
    /// The evaluator or trace builder encountered an impossible checked-data
    /// mismatch.
    #[error("model relation evaluation failed: {0:?}")]
    Fault(InternalFault),
}

/// Decide a checked model relation by enumerating reachable transition tuples
/// explicitly. No SMT encoding is used by this path.
///
/// # Errors
///
/// [`ModelRelationRefusal`] when the request does not supply each checked
/// execution's subject, or a subject cannot be admitted.
#[implements("FR-126-AC-33", "FR-126-AC-34")]
pub fn check_model_relation(
    request: ModelRelationCheckRequest<'_>,
    ctx: &mut EvalContext<'_>,
) -> Result<ModelRelationOutcome, ModelRelationRefusal> {
    let relation = match ModelRelationDescriptor::of_source(
        request.package,
        request.relation,
        ctx.bounds(),
        ctx.builder(),
    ) {
        Ok(relation) => relation,
        Err(fsl_semantics::model::observation::AdmissionFailure::Fault(fault)) => {
            return Err(ModelRelationRefusal::Fault(fault));
        }
        Err(failure) => {
            let refused = Err(ModelRelationRefusal::Model(ModelCheckRefusal::Admission(
                Box::new(failure),
            )));
            return settle_relation_stop(refused, ctx);
        }
    };
    check_model_relation_input(
        ModelRelationInput {
            fingerprint: request.fingerprint,
            spill_memory_ceiling_bytes: request.spill_memory_ceiling_bytes,
            relation: &relation,
            evaluator: request.package,
            subjects: request.subjects,
            limits: request.limits,
            max_depth: request.max_depth,
        },
        ctx,
    )
}

/// Decide an admitted relation through its route's evaluator.
///
/// # Errors
///
/// As [`check_model_relation`], without requiring a source package.
#[implements("FR-126-AC-33", "FR-126-AC-34")]
pub fn check_model_relation_input(
    request: ModelRelationInput<'_>,
    ctx: &mut EvalContext<'_>,
) -> Result<ModelRelationOutcome, ModelRelationRefusal> {
    check_model_relation_input_with_accounting(
        request,
        fsl_foundation::evidence::EvidenceMode::Checked,
        None,
        ctx,
    )
}

/// Resolve and validate one alias before entering its graph. A rejected
/// subject has neither a spill reservation nor a fingerprint input.
fn relation_subject<'a>(
    relation: &ModelRelationDescriptor,
    subject: &ModelSubject<'a>,
    expected: &str,
    ctx: &mut EvalContext<'_>,
) -> Result<ModelSystem<'a>, ModelRelationRefusal> {
    let expected_package = relation.model_package_identity(expected).ok_or_else(|| {
        ModelRelationRefusal::Fault(InternalFault::new("EN-1", "relation-alias-selected"))
    })?;
    let system = ModelSystem::for_model_identity(subject.simulation.clone(), expected_package, ctx)
        .map_err(|failure| {
            ModelRelationRefusal::Model(ModelCheckRefusal::Admission(Box::new(failure)))
        })?;
    let found = system.model().unwrap_or_default();
    if found != expected_package {
        return Err(ModelRelationRefusal::SubjectAlias {
            execution: relation
                .executions()
                .iter()
                .zip(relation.execution_aliases())
                .find(|(_, alias)| alias.as_str() == expected)
                .map(|((name, _), _)| name.clone())
                .unwrap_or_default(),
            expected: expected.to_owned(),
            found: found.to_owned(),
        });
    }
    check_model_bounds(&system, BOUND_POSITIONS, ctx)
        .map_err(|refusal| ModelRelationRefusal::Model(not_simulated(refusal)))?;
    Ok(system)
}

/// A stop is never a refusal: a refusal that carries a route stop settles as
/// the check's stopped outcome; every other refusal stays one.
fn settle_relation_stop(
    result: Result<ModelRelationOutcome, ModelRelationRefusal>,
    ctx: &EvalContext<'_>,
) -> Result<ModelRelationOutcome, ModelRelationRefusal> {
    match result {
        Err(ModelRelationRefusal::Model(refusal)) => {
            match super::check::settle_stop::<ModelTransition>(Err(refusal), ctx) {
                Ok(fsl_replay_base::model_check::outcome::ModelCheckOutcome::Stopped {
                    stop,
                    ..
                }) => Ok(ModelRelationOutcome::Stopped {
                    count: None,
                    stop,
                    stats: ModelRelationStats::default(),
                }),
                Ok(_) => Err(ModelRelationRefusal::Fault(InternalFault::new(
                    "EN-1",
                    "a-settled-refusal-is-a-stop",
                ))),
                Err(refusal) => Err(ModelRelationRefusal::Model(refusal)),
            }
        }
        other => other,
    }
}

/// Retain each entered subject graph's metadata before relation settlement can discard it.
#[implements("FR-621-AC-37")]
#[implements("FR-126-AC-33", "FR-126-AC-34", "FR-126-AC-35")]
#[doc(hidden)]
pub fn check_model_relation_input_with_accounting(
    request: ModelRelationInput<'_>,
    evidence_mode: fsl_foundation::evidence::EvidenceMode,
    accounting: Option<&mut Result<ItemAccounting, AccountingError>>,
    ctx: &mut EvalContext<'_>,
) -> Result<ModelRelationOutcome, ModelRelationRefusal> {
    let result = relation_run(request, evidence_mode, accounting, ctx);
    settle_relation_stop(result, ctx)
}

fn relation_run(
    request: ModelRelationInput<'_>,
    evidence_mode: fsl_foundation::evidence::EvidenceMode,
    mut accounting: Option<&mut Result<ItemAccounting, AccountingError>>,
    ctx: &mut EvalContext<'_>,
) -> Result<ModelRelationOutcome, ModelRelationRefusal> {
    let executions = request.relation.executions();
    let aliases = request.relation.aliases();
    super::check::reject_zero_spill_ceiling(request.spill_memory_ceiling_bytes)
        .map_err(ModelRelationRefusal::Model)?;
    if request.subjects.len() != aliases.len() {
        return Err(ModelRelationRefusal::SubjectCount {
            expected: aliases.len(),
            found: request.subjects.len(),
        });
    }

    let mut systems = Vec::with_capacity(request.subjects.len());
    let mut graphs = Vec::with_capacity(request.subjects.len());
    let mut stats = ModelRelationStats::default();
    let mut bounded_depth = None;
    for (subject, expected) in request.subjects.iter().zip(aliases) {
        let system = relation_subject(request.relation, subject, expected, ctx)?;
        let relation_system = RelationSystem { system: &system };
        let spill = match super::graph::admit_spill(
            request.spill_memory_ceiling_bytes,
            request.fingerprint,
            accounting.as_deref_mut(),
        ) {
            Ok(spill) => spill,
            Err(value) => {
                return Ok(ModelRelationOutcome::Stopped {
                    stop: ModelCheckLimit::SpillMemoryBytes.stop_record(value, None),
                    count: None,
                    stats,
                })
            }
        };
        let cancel = ctx.bounds().cancel().clone();
        let group = SymmetryGroup::default();
        let graph =
            retain_reduced_admitting_with_accounting(
                &relation_system,
                Reduction {
                    group: &group,
                    ample: None,
                },
                RetainConfig {
                    limits: request.limits.limits,
                    identity: IdentityLimits::default(),
                    max_depth: request.max_depth,
                    fingerprint: request.fingerprint,
                    spill_memory_ceiling_bytes: spill,
                },
                || cancel.poll() && cancel.cause().is_some(),
                |_: &ModelSimState, _: usize| Ok(()),
                accounting.as_deref_mut(),
                ctx,
            )
            .map_err(|error| {
                ModelRelationRefusal::Model(error.model_refusal(
                    filament_semantic_value::identity_limits::IdentityLimits::default(),
                ))
            })?;
        stats.states = stats
            .states
            .saturating_add(u64::try_from(graph.graph.states().len()).unwrap_or(u64::MAX));
        stats.transitions = stats
            .transitions
            .saturating_add(u64::try_from(graph.graph.edges().len()).unwrap_or(u64::MAX));
        match graph.outcome {
            Outcome::Exhaustive(_) => {}
            Outcome::BoundReached { depth, .. } => {
                bounded_depth = Some(u64::try_from(depth).unwrap_or(u64::MAX));
            }
            Outcome::Bounded { limit, .. } => {
                let (limit, value) = match limit {
                    fsl_eval::simulation::Limit::States(value) => {
                        (ModelCheckLimit::MaxStates, value)
                    }
                    fsl_eval::simulation::Limit::Transitions(value) => {
                        (ModelCheckLimit::MaxTransitions, value)
                    }
                };
                return Ok(ModelRelationOutcome::Stopped {
                    stop: limit.stop_record(u64::try_from(value).unwrap_or(u64::MAX), None),
                    count: None,
                    stats,
                });
            }
            Outcome::Cancelled { .. } => {
                let Some(cause) = ctx.bounds().cancel().cause() else {
                    return Err(ModelRelationRefusal::Fault(InternalFault::new(
                        "EN-1",
                        "a-cancelled-run-has-a-cause",
                    )));
                };
                let stop = StopRecord::from_kernel(Stop::Cancelled { cause }, "model.relation")
                    .expect("cancellation is a common stop record");
                return Ok(stopped(stop, stats));
            }
            stopped @ Outcome::Stopped { .. } => {
                if let Some(source) = cancel.cause() {
                    return Fail::from(Stop::Cancelled { cause: source }).settle(stats, ctx);
                }
                // An expansion that exhausted a bound is a stop too, never
                // undecided.
                if stopped.category() == Category::Incomplete {
                    return match graph.stop {
                        Some(ExpansionFailure::Stopped(record)) => {
                            Fail::from(record).settle(stats, ctx)
                        }
                        Some(failure) => Err(ModelRelationRefusal::Model(
                            ModelCheckRefusal::StateUnobservable(failure),
                        )),
                        None => Err(ModelRelationRefusal::Fault(InternalFault::new(
                            "S6a",
                            "relation-kernel-failure",
                        ))),
                    };
                }
                return Ok(ModelRelationOutcome::Undecided { stats });
            }
        }
        systems.push(system);
        graphs.push(graph.graph);
    }

    let alias_indices: BTreeMap<_, _> = aliases
        .iter()
        .enumerate()
        .map(|(index, alias)| (alias.as_str(), index))
        .collect();
    let execution_subjects: Vec<usize> = request
        .relation
        .execution_aliases()
        .iter()
        .map(|alias| {
            alias_indices
                .get(alias.as_str())
                .copied()
                .ok_or_else(|| InternalFault::new("EN-1", "relation-alias-has-a-subject"))
        })
        .collect::<Result<_, _>>()
        .map_err(ModelRelationRefusal::Fault)?;
    let operation_names: Vec<String> = executions
        .iter()
        .map(|(_, operation)| operation_name(operation))
        .collect::<Result<_, _>>()?;
    let edges: Vec<Vec<usize>> = operation_names
        .iter()
        .enumerate()
        .map(|(execution_index, operation)| {
            let graph = &graphs[execution_subjects[execution_index]];
            graph
                .edges()
                .iter()
                .enumerate()
                .filter_map(|(index, edge)| {
                    graph
                        .transition(edge)
                        .is_some_and(|transition| {
                            transition.transition.operation() == operation.as_str()
                        })
                        .then_some(index)
                })
                .collect()
        })
        .collect();

    if edges.iter().any(Vec::is_empty) {
        return Ok(if let Some(depth) = bounded_depth {
            ModelRelationOutcome::BoundReached { depth, stats }
        } else {
            closed_outcome(&request, &graphs, stats, evidence_mode)?
        });
    }

    let mut positions = vec![0usize; edges.len()];
    loop {
        if stats.relation_tuples >= request.limits.max_relation_tuples {
            let count = stats.relation_tuples.checked_add(1).ok_or_else(|| {
                ModelRelationRefusal::Fault(InternalFault::new("EN-1", "relation-count-fits"))
            })?;
            return Ok(ModelRelationOutcome::Stopped {
                stop: ModelCheckLimit::MaxRelationTuples.stop_record(
                    request.limits.max_relation_tuples,
                    Some(StopNeeded {
                        amount: filament_exact::Needed::Exact(count),
                        unit: StopUnit::Count,
                    }),
                ),
                count: Some(count),
                stats,
            });
        }
        let chosen: Vec<&RetainedEdge<RelationTransition>> = edges
            .iter()
            .zip(&positions)
            .enumerate()
            .map(|(index, (choices, position))| {
                &graphs[execution_subjects[index]].edges()[choices[*position]]
            })
            .collect();
        let observed = |pre: bool, ctx: &EvalContext<'_>| {
            chosen
                .iter()
                .enumerate()
                .map(|(index, edge)| {
                    let subject_index = execution_subjects[index];
                    let system = RelationSystem {
                        system: &systems[subject_index],
                    };
                    let (id, replays, observes) = if pre {
                        (
                            edge.source,
                            "relation-pre-state-replays",
                            "relation-pre-state-observes",
                        )
                    } else {
                        (
                            edge.target,
                            "relation-post-state-replays",
                            "relation-post-state-observes",
                        )
                    };
                    let state = graphs[subject_index]
                        .state_at(&system, id, ctx)
                        .map_err(|error| Fail::rebuild(error, replays))?;
                    systems[subject_index]
                        .observe(state.state(), ctx)
                        .map_err(|stop| Fail::expansion(stop, observes))
                })
                .collect::<Result<Vec<fsl_eval::simulation::model::StateObservation>, Fail>>()
        };
        let pre_observations = match observed(true, ctx) {
            Ok(observations) => observations,
            Err(fail) => return fail.settle(stats, ctx),
        };
        let post_observations = match observed(false, ctx) {
            Ok(observations) => observations,
            Err(fail) => return fail.settle(stats, ctx),
        };
        let pre: Vec<_> = pre_observations
            .iter()
            .map(|observation| observation.environment())
            .collect();
        let post: Vec<_> = post_observations
            .iter()
            .map(|observation| observation.environment())
            .collect();
        let transitions: Vec<&ModelTransition> = chosen
            .iter()
            .enumerate()
            .map(|(index, edge)| {
                let graph = &graphs[execution_subjects[index]];
                graph
                    .transition(edge)
                    .map(|transition| &transition.transition)
                    .ok_or_else(|| {
                        ModelRelationRefusal::Fault(InternalFault::new(
                            "EN-1",
                            "relation-edge-transition",
                        ))
                    })
            })
            .collect::<Result<_, _>>()?;
        let results: Vec<Option<&str>> = chosen
            .iter()
            .enumerate()
            .map(|(index, edge)| {
                let graph = &graphs[execution_subjects[index]];
                graph
                    .transition(edge)
                    .map(|transition| transition.result.as_deref())
                    .ok_or_else(|| {
                        ModelRelationRefusal::Fault(InternalFault::new(
                            "EN-1",
                            "relation-edge-transition",
                        ))
                    })
            })
            .collect::<Result<_, _>>()?;
        stats.relation_tuples = stats.relation_tuples.checked_add(1).ok_or_else(|| {
            ModelRelationRefusal::Fault(InternalFault::new("EN-1", "relation-count-fits"))
        })?;
        let evaluation = request
            .evaluator
            .evaluate_model_relation(
                request.relation,
                ModelRelationTuple {
                    transitions: &transitions,
                    results: &results,
                    pre: &pre,
                    post: &post,
                },
                ctx,
            )
            .map_err(ModelRelationRefusal::Fault)?;
        match evaluation {
            fsl_eval::value::ModelRelationEvaluation::Holds => {}
            fsl_eval::value::ModelRelationEvaluation::Refuted => {
                let traces = match relation_traces(
                    &graphs,
                    &systems,
                    &execution_subjects,
                    &chosen,
                    executions,
                    request.relation.execution_aliases(),
                    ctx,
                ) {
                    Ok(traces) => traces,
                    Err(fail) => return fail.settle(stats, ctx),
                };
                return Ok(ModelRelationOutcome::Refuted {
                    counterexample: Box::new(HyperCounterexample {
                        kind: HyperCounterexampleKind::StepTuple,
                        instance: Vec::new(),
                        traces,
                        trace_position: 0,
                    }),
                    stats,
                });
            }
            fsl_eval::value::ModelRelationEvaluation::Undefined(cause) => {
                let traces = match relation_traces(
                    &graphs,
                    &systems,
                    &execution_subjects,
                    &chosen,
                    executions,
                    request.relation.execution_aliases(),
                    ctx,
                ) {
                    Ok(traces) => traces,
                    Err(fail) => return fail.settle(stats, ctx),
                };
                let state_keys = match chosen
                    .iter()
                    .enumerate()
                    .map(|(index, edge)| {
                        exact_state_key(
                            &graphs[execution_subjects[index]],
                            &systems[execution_subjects[index]],
                            edge.target,
                            ctx,
                        )
                    })
                    .collect::<Result<_, _>>()
                {
                    Ok(keys) => keys,
                    Err(fail) => return fail.settle(stats, ctx),
                };
                let variables = executions
                    .iter()
                    .zip(request.relation.execution_aliases())
                    .map(|((variable, _), alias)| (variable.clone(), alias.clone()))
                    .collect();
                return Ok(ModelRelationOutcome::Refuted {
                    counterexample: Box::new(HyperCounterexample {
                        kind: HyperCounterexampleKind::Undefined(HyperUndefined {
                            position: 0,
                            state_keys,
                            variables,
                            locus: HyperLocus::RelationBody,
                            transition: None,
                            cause,
                        }),
                        instance: Vec::new(),
                        traces,
                        trace_position: 0,
                    }),
                    stats,
                });
            }
            fsl_eval::value::ModelRelationEvaluation::Undetermined(
                ClauseOutcome::KernelStopped(stop),
            ) => return Fail::from(stop).settle(stats, ctx),
            fsl_eval::value::ModelRelationEvaluation::Undetermined(_) => {
                return Ok(ModelRelationOutcome::Undecided { stats });
            }
        }
        if !advance_tuple(&mut positions, &edges) {
            break;
        }
    }
    Ok(if let Some(depth) = bounded_depth {
        ModelRelationOutcome::BoundReached { depth, stats }
    } else {
        closed_outcome(&request, &graphs, stats, evidence_mode)?
    })
}

#[implements("FR-126-AC-33")]
fn closed_outcome(
    request: &ModelRelationInput<'_>,
    graphs: &[RelationGraph],
    stats: ModelRelationStats,
    evidence_mode: fsl_foundation::evidence::EvidenceMode,
) -> Result<ModelRelationOutcome, ModelRelationRefusal> {
    if let Some(fingerprint) = request.fingerprint {
        let fingerprint_key_inputs = graphs
            .iter()
            .map(RelationGraph::fingerprint_key_inputs)
            .fold(0_u64, u64::saturating_add);
        Ok(ModelRelationOutcome::FingerprintComplete {
            fingerprint_bits: fingerprint.bits.get(),
            fingerprint_seed: fingerprint.seed.bytes(),
            fingerprint_key_inputs,
            stats,
        })
    } else if evidence_mode.is_checked() {
        Ok(ModelRelationOutcome::Holds {
            certificate: certificate(request, graphs)?,
            stats,
        })
    } else {
        Ok(ModelRelationOutcome::HoldsUnchecked { stats })
    }
}

fn advance_tuple(positions: &mut [usize], choices: &[Vec<usize>]) -> bool {
    for index in (0..positions.len()).rev() {
        positions[index] += 1;
        if positions[index] < choices[index].len() {
            return true;
        }
        positions[index] = 0;
    }
    false
}

fn relation_traces(
    graphs: &[RelationGraph],
    systems: &[ModelSystem<'_>],
    execution_subjects: &[usize],
    chosen: &[&RetainedEdge<RelationTransition>],
    executions: &[(String, filament_checked::model::operation::OperationKey)],
    aliases: &[String],
    ctx: &EvalContext<'_>,
) -> Result<Vec<HyperTrace>, Fail> {
    chosen
        .iter()
        .enumerate()
        .map(|(index, edge)| {
            trace_to_edge(
                &graphs[execution_subjects[index]],
                &systems[execution_subjects[index]],
                edge,
                &executions[index].0,
                &aliases[index],
                ctx,
            )
        })
        .collect()
}

#[implements("FR-126-AC-33", "FR-179-AC-2", "FR-179-AC-4")]
fn trace_to_edge(
    graph: &RelationGraph,
    system: &ModelSystem<'_>,
    last: &RetainedEdge<RelationTransition>,
    variable: &str,
    alias: &str,
    ctx: &EvalContext<'_>,
) -> Result<HyperTrace, Fail> {
    let fault = |invariant| Fail::Fault(InternalFault::new("S6a", invariant));
    let mut current = last.source;
    let mut path = Vec::new();
    loop {
        exec::poll(ctx).map_err(Fail::from)?;
        if let Some((initial_index, _)) = graph
            .initial()
            .iter()
            .enumerate()
            .find(|(_, initial)| **initial == current)
        {
            let initial =
                u32::try_from(initial_index).map_err(|_| fault("relation-initial-index-fits"))?;
            path.reverse();
            path.push(last.clone());
            let mut results = Vec::with_capacity(path.len());
            let steps = path
                .into_iter()
                .map(|edge| {
                    let transition = graph
                        .transition(&edge)
                        .ok_or_else(|| fault("relation-edge-transition"))?;
                    results.push(transition.result.clone());
                    Ok(HyperStep::Model(ModelStep {
                        transition: transition.transition.clone(),
                        post_state: exact_state_key(graph, system, edge.target, ctx)?,
                        delay: None,
                    }))
                })
                .collect::<Result<_, Fail>>()?;
            return Ok(HyperTrace {
                variable: variable.to_owned(),
                alias: alias.to_owned(),
                initial,
                steps,
                results,
                marks: Vec::new(),
            });
        }
        let state = graph
            .state(current)
            .ok_or_else(|| fault("relation-trace-state-exists"))?;
        if state.depth == 0 {
            return Err(fault("relation-trace-reaches-initial"));
        }
        let incoming = graph.edges().iter().find(|edge| {
            edge.target == current
                && graph
                    .state(edge.source)
                    .is_some_and(|source| source.depth.saturating_add(1) == state.depth)
        });
        let Some(incoming) = incoming else {
            return Err(fault("relation-trace-predecessor-exists"));
        };
        path.push(incoming.clone());
        current = incoming.source;
    }
}

#[implements("FR-126-AC-33", "FR-179-AC-2", "FR-179-AC-4")]
fn exact_state_key(
    graph: &RelationGraph,
    system: &ModelSystem<'_>,
    id: super::ProductStateId,
    ctx: &EvalContext<'_>,
) -> Result<StateKey, Fail> {
    let retained_system = RelationSystem { system };
    let state = graph
        .state_at(&retained_system, id, ctx)
        .map_err(|error| Fail::rebuild(error, "relation-state-reconstructs"))?;
    system
        .state_key(
            &state,
            filament_semantic_value::identity_limits::IdentityLimits::default(),
            ctx,
        )
        .map(|(_, key)| key)
        .map_err(|error| Fail::key(error, "relation-state-key-encodes"))
}

/// Write only the retained evidence; the independent checker recomputes it.
fn certificate(
    request: &ModelRelationInput<'_>,
    graphs: &[RelationGraph],
) -> Result<fsl_replay_base::model_check::outcome::ProductClosureCertificate, ModelRelationRefusal>
{
    let mut subjects = Vec::new();
    for (alias, graph) in request.relation.aliases().iter().zip(graphs) {
        let mut states = Vec::new();
        states
            .try_reserve_exact(graph.states().len())
            .map_err(|_| {
                ModelRelationRefusal::Fault(InternalFault::new(
                    "EN-1",
                    "relation-state-key-allocation",
                ))
            })?;
        for index in 0..graph.states().len() {
            let id = graph.id_at(index).ok_or_else(|| {
                ModelRelationRefusal::Fault(InternalFault::new(
                    "EN-1",
                    "relation-state-id",
                ))
            })?;
            let bytes = graph
                .canonical_key(id)
                .map_err(|_| {
                    ModelRelationRefusal::Fault(InternalFault::new(
                        "EN-1",
                        "relation-state-key-read",
                    ))
                })?
                .ok_or_else(|| {
                    ModelRelationRefusal::Fault(InternalFault::new(
                        "EN-1",
                        "relation-state-key-not-exact",
                    ))
                })?;
            states.push(StateKey::from_canonical_bytes(bytes));
        }
        states.sort();
        let mut executions = Vec::new();
        for ((name, operation), owner) in request
            .relation
            .executions()
            .iter()
            .zip(request.relation.execution_aliases())
        {
            if owner != alias {
                continue;
            }
            let operation = operation_name(operation)?;
            let transitions = graph
                .edges()
                .iter()
                .filter(|edge| {
                    graph
                        .transition(edge)
                        .is_some_and(|transition| transition.transition.operation() == operation)
                })
                .map(|edge| {
                    let transition = graph.transition(edge).ok_or_else(|| {
                        ModelRelationRefusal::Fault(InternalFault::new(
                            "EN-1",
                            "relation-edge-transition",
                        ))
                    })?;
                    let state_key = |id| {
                        graph
                            .canonical_key(id)
                            .map_err(|_| {
                                ModelRelationRefusal::Fault(InternalFault::new(
                                    "EN-1",
                                    "relation-edge-state-key-read",
                                ))
                            })?
                            .map(StateKey::from_canonical_bytes)
                            .ok_or_else(|| {
                                ModelRelationRefusal::Fault(InternalFault::new(
                                    "EN-1",
                                    "relation-edge-state-key-not-exact",
                                ))
                            })
                    };
                    Ok(fsl_replay_base::model_check::outcome::HyperTransitionEdge {
                        pre_state: state_key(edge.source)?,
                        transition: transition.transition.clone(),
                        post_state: state_key(edge.target)?,
                        result: transition.result.clone(),
                    })
                })
                .collect::<Result<Vec<_>, ModelRelationRefusal>>()?;
            executions.push(fsl_replay_base::model_check::outcome::HyperExecutionEdges {
                execution: name.clone(),
                transitions,
            });
        }
        subjects.push(fsl_replay_base::model_check::outcome::HyperSubjectClosure {
            alias: alias.clone(),
            states,
            executions,
        });
    }
    Ok(
        fsl_replay_base::model_check::outcome::ProductClosureCertificate {
            form: filament_checked::model::hyper::HyperForm::StepRelation,
            instance: Vec::new(),
            reduction: None,
            closure: fsl_replay_base::model_check::outcome::ProductClosure::Relation(subjects),
            components: None,
        },
    )
}
