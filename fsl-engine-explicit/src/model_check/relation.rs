// SPDX-License-Identifier: AGPL-3.0-or-later
//! FSL FR-179: explicit-state checking of a relation over reachable model
//! transitions. Each execution ranges over the reachable edges of its named
//! operation; the tuple product is enumerated in execution and edge order.

use filament_checked::model::hyper::CheckedModelRelation;
use filament_exact::{Cancel, Meter, ScalarLimits};
use filament_semantic_value::catalog::{CatalogCode, InternalFault};
use filament_semantic_value::identity_limits::IdentityLimits;
use filament_semantic_value::model_transition::ModelTransition;
use fsl_eval::model_subject::ModelSubject;
use fsl_eval::simulation::model::{
    check_model_bounds, ModelEvaluator, ModelFinding, ModelKey, ModelRelationDescriptor,
    ModelRelationTransition as RelationTransition, ModelRelationTuple, ModelSimState, ModelSystem,
};
use fsl_eval::simulation::{
    Expansion, ExpansionStop, Outcome, StateKey, SymmetryGroup, TransitionSystem,
};
use fsl_foundation::budget::{
    Budget, BudgetStop, OutputAdmission, OutputAdmissionFailure, OutputAdmissionLimits,
};
use fsl_package::CheckedPackage;
use fsl_replay_base::model_check::counterexample::ModelStep;
use fsl_replay_base::model_check::hyper_counterexample::{
    HyperCounterexample, HyperCounterexampleKind, HyperLocus, HyperStep, HyperTrace, HyperUndefined,
};
use fsl_replay_base::outcome::accounting::{AccountingError, ItemAccounting};
use fsl_replay_base::result::terminal_data::{ModelCheckLimit, ReachedLimit};

use ix_trace_rs::implements;
use std::cell::RefCell;
use std::collections::BTreeMap;

use super::check::{not_simulated, BOUND_POSITIONS};
use super::graph::{
    retain_reduced_admitting_with_edges_and_accounting, RetainConfig, RetainedEdge, RetainedGraph,
    RetainedTransitionSystem, StateRebuildError,
};
use crate::model_check::refusal::ModelCheckRefusal;

type RelationGraph = RetainedGraph<ModelSimState, RelationTransition, ModelFinding, Vec<u8>>;
const RELATION_RETAINED_STOP: CatalogCode =
    CatalogCode::new("resource_exhausted", "relation-retained-bytes");

fn retained_reached(stop: BudgetStop) -> Result<Option<ReachedLimit>, ModelRelationRefusal> {
    match stop {
        BudgetStop::Limit(limit) => Ok(Some(ReachedLimit {
            limit: ModelCheckLimit::AnalysisRetainedBytes,
            value: limit.configured_bound(),
        })),
        BudgetStop::Cancelled(_) => Ok(None),
        BudgetStop::Accounting(_) | BudgetStop::NotHeld(_) => Err(ModelRelationRefusal::Fault(
            InternalFault::new("EN-1", "relation-retained-accounting-owner"),
        )),
    }
}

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
    cancel: &'s Cancel,
    stop: RefCell<Option<ExpansionStop>>,
}

impl TransitionSystem for RelationSystem<'_, '_> {
    type State = ModelSimState;
    type TransitionId = RelationTransition;
    type Key = ModelKey;
    type Finding = ModelFinding;

    type InitialError = ExpansionStop;

    fn same_successor_payload(&self, left: &ModelSimState, right: &ModelSimState) -> bool {
        self.system.same_successor_payload(left, right)
    }

    fn initial_iter(&self) -> impl Iterator<Item = Result<Self::State, Self::InitialError>> + '_ {
        self.system.generated_initial().map(|initial| {
            initial.map_err(|stop| {
                self.stop.replace(Some(stop));
                stop
            })
        })
    }

    fn key(&self, state: &Self::State) -> Self::Key {
        self.system.key(state)
    }

    fn successors(
        &self,
        state: &Self::State,
    ) -> Result<Expansion<Self::TransitionId, Self::State, Self::Finding>, ExpansionStop> {
        match self.system.relation_successors(state, self.cancel) {
            Ok(expansion) => Ok(expansion),
            Err(stop) => {
                self.stop.replace(Some(stop));
                Err(stop)
            }
        }
    }
}

impl RelationSystem<'_, '_> {
    fn take_stop(&self) -> Option<ExpansionStop> {
        self.stop.borrow_mut().take()
    }
}

impl RetainedTransitionSystem for RelationSystem<'_, '_> {
    type Reconstruction = Vec<u8>;

    fn reconstruction(
        &self,
        state: &Self::State,
    ) -> Result<Self::Reconstruction, filament_canonical::Error> {
        filament_canonical::to_vec(
            &self.system.key(state),
            filament_canonical::Limits::new(IdentityLimits::default().input_bytes),
        )
    }

    fn restore(
        &self,
        reconstruction: &Self::Reconstruction,
    ) -> Result<Self::State, StateRebuildError> {
        self.system
            .restore_state_key_for_reconstruction(reconstruction, IdentityLimits::default())
            .map_err(|error| StateRebuildError::Restore(error.to_string()))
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
    /// The S6a budget for each relation-body evaluation.
    pub meter: ScalarLimits,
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
    /// A fresh S6a budget for each body evaluation.
    pub meter: ScalarLimits,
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
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum ModelRelationOutcome {
    /// Every tuple in the product of reachable transition sets satisfied the
    /// relation body.
    Holds {
        /// Independently checkable reachable subject closures.
        certificate: fsl_replay_base::model_check::outcome::ProductClosureCertificate,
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
    /// A graph or tuple budget stopped the check.
    Stopped {
        /// Original cause for a component expansion stop.
        cause: Option<filament_semantic_value::catalog::CatalogCode>,
        /// The reached request limit, when applicable.
        limit: Option<ReachedLimit>,
        /// Number of tuples at the tuple budget, when applicable.
        count: Option<u64>,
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
    cancel: &Cancel,
) -> Result<ModelRelationOutcome, ModelRelationRefusal> {
    let relation = ModelRelationDescriptor::of_source(request.package, request.relation)
        .map_err(ModelRelationRefusal::Fault)?;
    check_model_relation_input(
        ModelRelationInput {
            fingerprint: request.fingerprint,
            spill_memory_ceiling_bytes: request.spill_memory_ceiling_bytes,
            relation: &relation,
            evaluator: request.package,
            subjects: request.subjects,
            limits: request.limits,
            max_depth: request.max_depth,
            meter: request.meter,
        },
        cancel,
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
    cancel: &Cancel,
) -> Result<ModelRelationOutcome, ModelRelationRefusal> {
    let mut output_owner = OutputAdmission::new(OutputAdmissionLimits {
        work_units: u64::MAX,
        output_bytes: u64::MAX,
    });
    check_model_relation_input_with_accounting(request, cancel, &mut output_owner, None)
}

/// Resolve and validate one alias before entering its graph. A rejected
/// subject has neither a spill reservation nor a fingerprint input.
fn relation_subject<'a>(
    relation: &ModelRelationDescriptor,
    subject: &ModelSubject<'a>,
    expected: &str,
) -> Result<ModelSystem<'a>, ModelRelationRefusal> {
    let expected_package = relation.model_package_identity(expected).ok_or_else(|| {
        ModelRelationRefusal::Fault(InternalFault::new("EN-1", "relation-alias-selected"))
    })?;
    let system = ModelSystem::for_model_identity(subject.simulation.clone(), expected_package)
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
    check_model_bounds(&system, BOUND_POSITIONS)
        .map_err(|refusal| ModelRelationRefusal::Model(not_simulated(refusal)))?;
    Ok(system)
}

/// Retain each entered subject graph's metadata before relation settlement can discard it.
#[implements("FR-621-AC-37")]
#[implements("FR-126-AC-33", "FR-126-AC-34", "FR-126-AC-35")]
#[doc(hidden)]
pub fn check_model_relation_input_with_accounting(
    request: ModelRelationInput<'_>,
    cancel: &Cancel,
    output_owner: &mut OutputAdmission,
    accounting: Option<&mut Result<ItemAccounting, AccountingError>>,
) -> Result<ModelRelationOutcome, ModelRelationRefusal> {
    let retained =
        fsl_engine_kernel::engine_kernel::subject::published_item_budget(request.meter, cancel);
    check_model_relation_input_with_accounting_and_retained(
        request,
        cancel,
        output_owner,
        &retained,
        accounting,
    )
}

/// Decide a relation using the same request R ledger as product retention.
#[doc(hidden)]
pub fn check_model_relation_input_with_accounting_and_retained(
    request: ModelRelationInput<'_>,
    cancel: &Cancel,
    output_owner: &mut OutputAdmission,
    retained: &Budget,
    mut accounting: Option<&mut Result<ItemAccounting, AccountingError>>,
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
        let system = relation_subject(request.relation, subject, expected)?;
        let relation_system = RelationSystem {
            system: &system,
            cancel,
            stop: RefCell::new(None),
        };
        let retained_stop = RefCell::new(None);
        let spill = match super::graph::admit_spill(
            request.spill_memory_ceiling_bytes,
            request.fingerprint,
            accounting.as_deref_mut(),
        ) {
            Ok(spill) => spill,
            Err(value) => {
                return Ok(ModelRelationOutcome::Stopped {
                    cause: None,
                    limit: Some(ReachedLimit {
                        limit: ModelCheckLimit::SpillMemoryBytes,
                        value,
                    }),
                    count: None,
                    stats,
                })
            }
        };
        let graph =
            retain_reduced_admitting_with_edges_and_accounting(
                &relation_system,
                &SymmetryGroup::default(),
                None,
                RetainConfig {
                    limits: request.limits.limits,
                    identity: IdentityLimits::default(),
                    max_depth: request.max_depth,
                    fingerprint: request.fingerprint,
                    spill_memory_ceiling_bytes: spill,
                },
                || cancel.poll() && cancel.cause().is_some(),
                |_: &ModelSimState, key_bytes| {
                    // Logical R is the canonical key retained for lookup and
                    // the same bytes retained as the state identity. Avoid
                    // host-dependent `size_of` accounting.
                    let bytes = u64::try_from(key_bytes)
                        .unwrap_or(u64::MAX)
                        .saturating_mul(2);
                    match retained.charge(fsl_foundation::Setting::AnalysisRetainedBytes, bytes) {
                        Ok(()) => Ok(()),
                        Err(stop) => {
                            retained_stop.replace(Some(stop));
                            Err(RELATION_RETAINED_STOP)
                        }
                    }
                },
                |_: &RelationTransition, key_bytes| {
                    // An edge retains its canonical transition key once.
                    let bytes = u64::try_from(key_bytes).unwrap_or(u64::MAX);
                    match retained.charge(fsl_foundation::Setting::AnalysisRetainedBytes, bytes) {
                        Ok(()) => Ok(()),
                        Err(stop) => {
                            retained_stop.replace(Some(stop));
                            Err(RELATION_RETAINED_STOP)
                        }
                    }
                },
                accounting.as_deref_mut(),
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
        let component_stop = relation_system.take_stop();
        if matches!(
            &graph.outcome,
            Outcome::Stopped { cause, .. } if *cause == RELATION_RETAINED_STOP
        ) {
            let stop = retained_stop.into_inner().ok_or_else(|| {
                ModelRelationRefusal::Fault(InternalFault::new(
                    "EN-1",
                    "relation-retained-stop-has-owner-cause",
                ))
            })?;
            return Ok(ModelRelationOutcome::Stopped {
                cause: None,
                limit: retained_reached(stop)?,
                count: None,
                stats,
            });
        }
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
                    cause: None,
                    limit: Some(ReachedLimit {
                        limit,
                        value: u64::try_from(value).unwrap_or(u64::MAX),
                    }),
                    count: None,
                    stats,
                });
            }
            Outcome::Cancelled { .. } => {
                return Ok(ModelRelationOutcome::Stopped {
                    cause: None,
                    limit: None,
                    count: None,
                    stats,
                });
            }
            Outcome::Stopped { cause, .. } => {
                if let Some(stop) = component_stop {
                    if let Some(requested) = stop.allocation_requested {
                        return Err(ModelRelationRefusal::Model(
                            fsl_foundation::diagnostic::EncodingRefusal::Allocation { requested }
                                .into(),
                        ));
                    }
                    let limit = match stop.limit {
                        Some(fsl_eval::simulation::ExpansionLimit::EvaluationMeter(counter)) => {
                            Some(ReachedLimit {
                                limit: ModelCheckLimit::EvaluationMeter { counter },
                                value: fsl_replay_base::model_check::limits::meter_bound(
                                    &subject.simulation.limits.meter,
                                    counter,
                                ),
                            })
                        }
                        Some(fsl_eval::simulation::ExpansionLimit::MaxCandidates) => {
                            Some(ReachedLimit {
                                limit: ModelCheckLimit::MaxCandidates,
                                value: u64::try_from(
                                    subject.simulation.limits.expansion.max_candidates,
                                )
                                .unwrap_or(u64::MAX),
                            })
                        }
                        None => None,
                    };
                    return Ok(ModelRelationOutcome::Stopped {
                        cause: Some(stop.cause),
                        limit,
                        count: None,
                        stats,
                    });
                }
                return Ok(ModelRelationOutcome::Stopped {
                    cause: Some(cause),
                    limit: None,
                    count: None,
                    stats,
                });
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
            closed_outcome(&request, &graphs, stats)?
        });
    }

    let mut positions = vec![0usize; edges.len()];
    loop {
        if cancel.poll() {
            return Ok(ModelRelationOutcome::Stopped {
                cause: None,
                limit: None,
                count: None,
                stats,
            });
        }
        if stats.relation_tuples >= request.limits.max_relation_tuples {
            return Ok(ModelRelationOutcome::Stopped {
                cause: None,
                limit: Some(ReachedLimit {
                    limit: ModelCheckLimit::MaxRelationTuples,
                    value: request.limits.max_relation_tuples,
                }),
                count: Some(stats.relation_tuples.checked_add(1).ok_or_else(|| {
                    ModelRelationRefusal::Fault(InternalFault::new("EN-1", "relation-count-fits"))
                })?),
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
        if let Err(OutputAdmissionFailure::Work { limit, .. }) = output_owner.admit_work(1) {
            return Ok(ModelRelationOutcome::Stopped {
                cause: None,
                limit: Some(ReachedLimit {
                    limit: ModelCheckLimit::EvaluationMeter {
                        counter: filament_exact::LimitKind::WorkUnits,
                    },
                    value: limit,
                }),
                count: Some(stats.relation_tuples.saturating_add(1)),
                stats,
            });
        }
        let pre_observations: Vec<fsl_eval::simulation::model::StateObservation> = chosen
            .iter()
            .enumerate()
            .map(|(index, edge)| {
                let subject_index = execution_subjects[index];
                let system = RelationSystem {
                    system: &systems[subject_index],
                    cancel,
                    stop: RefCell::new(None),
                };
                graphs[subject_index]
                    .state_at(&system, edge.source)
                    .map_err(|_| InternalFault::new("S6a", "relation-pre-state-replays"))
                    .and_then(|state| {
                        systems[subject_index]
                            .observe(state.state())
                            .map_err(|_| InternalFault::new("S6a", "relation-pre-state-observes"))
                    })
            })
            .collect::<Result<_, _>>()
            .map_err(ModelRelationRefusal::Fault)?;
        let post_observations: Vec<fsl_eval::simulation::model::StateObservation> = chosen
            .iter()
            .enumerate()
            .map(|(index, edge)| {
                let subject_index = execution_subjects[index];
                let system = RelationSystem {
                    system: &systems[subject_index],
                    cancel,
                    stop: RefCell::new(None),
                };
                graphs[subject_index]
                    .state_at(&system, edge.target)
                    .map_err(|_| InternalFault::new("S6a", "relation-post-state-replays"))
                    .and_then(|state| {
                        systems[subject_index]
                            .observe(state.state())
                            .map_err(|_| InternalFault::new("S6a", "relation-post-state-observes"))
                    })
            })
            .collect::<Result<_, _>>()
            .map_err(ModelRelationRefusal::Fault)?;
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
        let mut evaluation_meter = Meter::new(request.meter);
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
                &mut evaluation_meter,
            )
            .map_err(ModelRelationRefusal::Fault)?;
        match evaluation {
            fsl_eval::value::ModelRelationEvaluation::Holds => {}
            fsl_eval::value::ModelRelationEvaluation::Refuted => {
                if let Err(stop) = retained.charge(
                    fsl_foundation::Setting::AnalysisRetainedBytes,
                    relation_evidence_bytes(&graphs, &execution_subjects, &chosen),
                ) {
                    let limit = retained_reached(stop)?;
                    return Ok(ModelRelationOutcome::Stopped {
                        cause: None,
                        limit,
                        count: None,
                        stats,
                    });
                }
                let traces = relation_traces(
                    &graphs,
                    &systems,
                    cancel,
                    &execution_subjects,
                    &chosen,
                    executions,
                    request.relation.execution_aliases(),
                )
                .map_err(ModelRelationRefusal::Fault)?;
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
                if let Err(stop) = retained.charge(
                    fsl_foundation::Setting::AnalysisRetainedBytes,
                    relation_evidence_bytes(&graphs, &execution_subjects, &chosen),
                ) {
                    let limit = retained_reached(stop)?;
                    return Ok(ModelRelationOutcome::Stopped {
                        cause: None,
                        limit,
                        count: None,
                        stats,
                    });
                }
                let traces = relation_traces(
                    &graphs,
                    &systems,
                    cancel,
                    &execution_subjects,
                    &chosen,
                    executions,
                    request.relation.execution_aliases(),
                )
                .map_err(ModelRelationRefusal::Fault)?;
                let state_keys = chosen
                    .iter()
                    .enumerate()
                    .map(|(index, edge)| {
                        exact_state_key(
                            &graphs[execution_subjects[index]],
                            &systems[execution_subjects[index]],
                            cancel,
                            edge.target,
                        )
                    })
                    .collect::<Result<_, _>>()
                    .map_err(ModelRelationRefusal::Fault)?;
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
        closed_outcome(&request, &graphs, stats)?
    })
}

#[implements("FR-126-AC-33")]
fn closed_outcome(
    request: &ModelRelationInput<'_>,
    graphs: &[RelationGraph],
    stats: ModelRelationStats,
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
    } else {
        Ok(ModelRelationOutcome::Holds {
            certificate: certificate(request, graphs)?,
            stats,
        })
    }
}

fn relation_evidence_bytes(
    graphs: &[RelationGraph],
    execution_subjects: &[usize],
    chosen: &[&RetainedEdge<RelationTransition>],
) -> u64 {
    chosen
        .iter()
        .enumerate()
        .fold(0_u64, |total, (index, edge)| {
            let Some(graph) = execution_subjects
                .get(index)
                .and_then(|subject| graphs.get(*subject))
            else {
                return u64::MAX;
            };
            let endpoint_bytes = [edge.source, edge.target].iter().fold(0_u64, |bytes, id| {
                bytes.saturating_add(
                    graph
                        .identity(*id)
                        .map_or(0, |key| u64::try_from(key.len()).unwrap_or(u64::MAX)),
                )
            });
            let transition_bytes = graph
                .transition(edge)
                .and_then(|transition| {
                    filament_canonical::to_vec(
                        transition,
                        filament_canonical::Limits::new(IdentityLimits::default().input_bytes),
                    )
                    .ok()
                })
                .map_or(u64::MAX, |bytes| {
                    u64::try_from(bytes.len()).unwrap_or(u64::MAX)
                });
            total
                .saturating_add(64)
                .saturating_add(endpoint_bytes)
                .saturating_add(transition_bytes)
        })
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
    cancel: &Cancel,
    execution_subjects: &[usize],
    chosen: &[&RetainedEdge<RelationTransition>],
    executions: &[(String, filament_checked::model::operation::OperationKey)],
    aliases: &[String],
) -> Result<Vec<HyperTrace>, InternalFault> {
    chosen
        .iter()
        .enumerate()
        .map(|(index, edge)| {
            trace_to_edge(
                &graphs[execution_subjects[index]],
                &systems[execution_subjects[index]],
                cancel,
                edge,
                &executions[index].0,
                &aliases[index],
            )
        })
        .collect()
}

#[implements("FR-126-AC-33", "FR-179-AC-2", "FR-179-AC-4")]
fn trace_to_edge(
    graph: &RelationGraph,
    system: &ModelSystem<'_>,
    cancel: &Cancel,
    last: &RetainedEdge<RelationTransition>,
    variable: &str,
    alias: &str,
) -> Result<HyperTrace, InternalFault> {
    let mut current = last.source;
    let mut path = Vec::new();
    loop {
        if let Some((initial_index, _)) = graph
            .initial()
            .iter()
            .enumerate()
            .find(|(_, initial)| **initial == current)
        {
            let initial = u32::try_from(initial_index)
                .map_err(|_| InternalFault::new("S6a", "relation-initial-index-fits"))?;
            path.reverse();
            path.push(last.clone());
            let mut results = Vec::with_capacity(path.len());
            let steps = path
                .into_iter()
                .map(|edge| {
                    let transition = graph
                        .transition(&edge)
                        .ok_or_else(|| InternalFault::new("S6a", "relation-edge-transition"))?;
                    results.push(transition.result.clone());
                    Ok(HyperStep::Model(ModelStep {
                        transition: transition.transition.clone(),
                        post_state: exact_state_key(graph, system, cancel, edge.target)?,
                        delay: None,
                    }))
                })
                .collect::<Result<_, _>>()?;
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
            .ok_or_else(|| InternalFault::new("S6a", "relation-trace-state-exists"))?;
        if state.depth == 0 {
            return Err(InternalFault::new("S6a", "relation-trace-reaches-initial"));
        }
        let incoming = graph.edges().iter().find(|edge| {
            edge.target == current
                && graph
                    .state(edge.source)
                    .is_some_and(|source| source.depth.saturating_add(1) == state.depth)
        });
        let Some(incoming) = incoming else {
            return Err(InternalFault::new(
                "S6a",
                "relation-trace-predecessor-exists",
            ));
        };
        path.push(incoming.clone());
        current = incoming.source;
    }
}

#[implements("FR-126-AC-33", "FR-179-AC-2", "FR-179-AC-4")]
fn exact_state_key(
    graph: &RelationGraph,
    system: &ModelSystem<'_>,
    cancel: &Cancel,
    id: super::ProductStateId,
) -> Result<StateKey, InternalFault> {
    let retained_system = RelationSystem {
        system,
        cancel,
        stop: RefCell::new(None),
    };
    let state = graph
        .state_at(&retained_system, id)
        .map_err(|_| InternalFault::new("S6a", "relation-state-reconstructs"))?;
    system
        .state_key(
            &state,
            filament_semantic_value::identity_limits::IdentityLimits::default(),
        )
        .map(|(_, key)| key)
        .map_err(|_| InternalFault::new("S6a", "relation-state-key-encodes"))
}

/// Write only the retained evidence; the independent checker recomputes it.
fn certificate(
    request: &ModelRelationInput<'_>,
    graphs: &[RelationGraph],
) -> Result<fsl_replay_base::model_check::outcome::ProductClosureCertificate, ModelRelationRefusal>
{
    let mut subjects = Vec::new();
    for (alias, graph) in request.relation.aliases().iter().zip(graphs) {
        let mut states: Vec<_> = graph
            .states()
            .iter()
            .map(|state| {
                StateKey::from_canonical_bytes(
                    state
                        .key
                        .as_ref()
                        .expect("relation retains exact keys")
                        .clone(),
                )
            })
            .collect();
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
                            .state(id)
                            .map(|state| {
                                StateKey::from_canonical_bytes(
                                    state
                                        .key
                                        .as_ref()
                                        .expect("relation retains exact keys")
                                        .clone(),
                                )
                            })
                            .ok_or_else(|| {
                                ModelRelationRefusal::Fault(InternalFault::new(
                                    "EN-1",
                                    "relation-edge-state",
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
