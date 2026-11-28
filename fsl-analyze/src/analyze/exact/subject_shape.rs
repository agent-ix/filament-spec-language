// SPDX-License-Identifier: AGPL-3.0-or-later
//! The producer's own reading of whether a probabilistic subject's model
//! graph is acyclic (FR-1051 P-5): its own breadth-first model graph, built
//! under the item's work allowance and the certificate's storage, state,
//! edge and scalar ceilings, and its own topological order. The checker
//! reads the same question with its own code; neither calls the other.
//!
//! A cyclic graph, an initial state that is not unique and a draw with
//! several post-states read as "not acyclic", the answer that keeps the
//! native path-set search off the subject (FR-202). Every other stop is a
//! typed refusal: the exhausted ceiling, the key owner's refusal, the
//! expansion stop or the cancellation cause.

use std::collections::{BTreeMap, BTreeSet, VecDeque};

use filament_exact::{Cancel, Rational};
use fsl_eval::simulation::model::{ModelKeyError, ModelSimState, ModelSystem};
use fsl_eval::simulation::TransitionSystem;
use fsl_foundation::IdentityLimits;
use fsl_replay::{
    ExactProbBuildIssue, ExactProbLimits, ProbabilityDocumentError, ProbabilityDocumentLimit,
    ProbabilityKeyAdmission,
};

/// A state of the producer's model graph, labelled by its raw model key.
struct Node {
    successors: Vec<Vec<Edge>>,
}

/// One positive-probability successor.
struct Edge {
    target: Vec<u8>,
    probability: Rational,
}

/// The ceilings the reading runs under, taken from the item's limits.
#[derive(Clone, Copy)]
struct Ceilings {
    storage_bytes: u64,
    states: usize,
    edges: usize,
    scalar_bits: u64,
}

/// Why the graph build stopped before it decided the shape.
enum Stop {
    /// The subject's shape is outside the acyclic native profile.
    NotNative,
    /// A typed refusal the item reports.
    Refused(ProbabilityDocumentError),
}

impl From<ProbabilityDocumentError> for Stop {
    fn from(error: ProbabilityDocumentError) -> Self {
        Self::Refused(error)
    }
}

/// Whether `system`'s model graph from its one initial state is acyclic.
///
/// # Errors
/// The exhausted state, edge, storage or scalar ceiling; the key owner's or
/// accounting refusal; an expansion or undecided-successor stop; or the
/// cancellation cause.
pub fn acyclic_model_graph(
    system: &ModelSystem<'_>,
    limits: &ExactProbLimits,
    cancel: &Cancel,
) -> Result<bool, ProbabilityDocumentError> {
    acyclic_model_graph_with_identity(system, limits, cancel, IdentityLimits::default())
}

/// [`acyclic_model_graph`] under an explicit owner identity ceiling.
///
/// # Errors
/// As [`acyclic_model_graph`].
pub fn acyclic_model_graph_with_identity(
    system: &ModelSystem<'_>,
    limits: &ExactProbLimits,
    cancel: &Cancel,
    identity: IdentityLimits,
) -> Result<bool, ProbabilityDocumentError> {
    let ceilings = Ceilings {
        storage_bytes: limits.document.storage_bytes,
        states: limits.model.limits.max_states,
        edges: limits.model.limits.max_transitions,
        scalar_bits: limits.max_rational_bits,
    };
    // The item's system hands out meters under its one work allowance, so
    // this reading spends what the item's build left (FR-203).
    let mut meter = system.fresh_meter().with_cancel(cancel.clone());
    let mut storage = 0_u64;
    let graph = match build(system, ceilings, identity, cancel, &mut meter, &mut storage) {
        Ok(graph) => graph,
        Err(Stop::NotNative) => return Ok(false),
        Err(Stop::Refused(error)) => return Err(error),
    };
    for (key, node) in &graph {
        tick(cancel, &mut meter)?;
        charge(
            &mut storage,
            ceilings.storage_bytes,
            key.len()
                .saturating_mul(3)
                .saturating_add(std::mem::size_of::<fsl_replay::ProbabilityProductKey>() * 3),
        )?;
        for edge in node.successors.iter().flatten() {
            tick(cancel, &mut meter)?;
            scalar(&edge.probability, ceilings.scalar_bits)?;
        }
    }
    has_topological_order(&graph, cancel)
}

fn stopped(cancel: &Cancel) -> Result<(), ProbabilityDocumentError> {
    if let Some(cause) = cancel.tripped() {
        return Err(ProbabilityDocumentError::Cancelled(cause));
    }
    if cancel.poll() {
        if let Some(cause) = cancel.tripped() {
            return Err(ProbabilityDocumentError::Cancelled(cause));
        }
    }
    Ok(())
}

/// One visited graph member, charged to the item's work.
fn tick(
    cancel: &Cancel,
    meter: &mut filament_exact::Meter,
) -> Result<(), ProbabilityDocumentError> {
    stopped(cancel)?;
    meter
        .charge(filament_exact::Charge::new(
            filament_exact::ChargePoint::CollectionMemberTest,
        ))
        .map_err(|incomplete| match cancel.tripped() {
            Some(cause) => ProbabilityDocumentError::Cancelled(cause),
            None => ProbabilityDocumentError::Accounting(Box::new(incomplete)),
        })
}

fn charge(used: &mut u64, bound: u64, bytes: usize) -> Result<(), ProbabilityDocumentError> {
    let actual = used.saturating_add(u64::try_from(bytes).unwrap_or(u64::MAX));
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

fn scalar(value: &Rational, bits: u64) -> Result<(), ProbabilityDocumentError> {
    let widest = value
        .numerator()
        .magnitude_bits()
        .max(value.denominator().magnitude_bits());
    if widest > bits {
        return Err(ProbabilityDocumentError::Limit {
            limit: ProbabilityDocumentLimit::RationalBits,
            bound: bits,
            actual: widest,
        });
    }
    Ok(())
}

fn limit(limit: ProbabilityDocumentLimit, bound: usize) -> Stop {
    let bound = u64::try_from(bound).unwrap_or(u64::MAX);
    Stop::Refused(ProbabilityDocumentError::Limit {
        limit,
        bound,
        actual: bound.saturating_add(1),
    })
}

fn too_many() -> Stop {
    limit(ProbabilityDocumentLimit::Edges, usize::MAX)
}

/// The model graph breadth-first from the one initial state, keyed by raw
/// model-state keys (private equality labels, never certificate evidence).
fn build(
    system: &ModelSystem<'_>,
    ceilings: Ceilings,
    identity: IdentityLimits,
    cancel: &Cancel,
    meter: &mut filament_exact::Meter,
    storage: &mut u64,
) -> Result<BTreeMap<Vec<u8>, Node>, Stop> {
    stopped(cancel)?;
    let initial = system.initial();
    let [first] = <[ModelSimState; 1]>::try_from(initial).map_err(|_| Stop::NotNative)?;
    if ceilings.states == 0 {
        return Err(limit(ProbabilityDocumentLimit::States, ceilings.states));
    }
    let key = |state: &ModelSimState,
               meter: &mut filament_exact::Meter,
               storage: &mut u64|
     -> Result<Vec<u8>, Stop> {
        let mut admission =
            ProbabilityKeyAdmission::new(meter, storage, ceilings.storage_bytes, cancel);
        system
            .state_key_bytes_with_budget(state, identity, &mut admission, cancel)
            .map_err(|error: ModelKeyError| Stop::Refused(admission.refusal(error)))
    };
    let reserve =
        |meter: &mut filament_exact::Meter, storage: &mut u64, bytes: usize| -> Result<(), Stop> {
            let mut admission =
                ProbabilityKeyAdmission::new(meter, storage, ceilings.storage_bytes, cancel);
            filament_exact::Reservation::reserve(&mut admission, bytes)
                .map_err(|_| Stop::Refused(admission.refusal(ModelKeyError::Denied)))
        };
    let pair = std::mem::size_of::<(fsl_replay::ProbabilityProductKey, ModelSimState)>();
    let label = std::mem::size_of::<fsl_replay::ProbabilityProductKey>();
    // One retained state: its label, its terminal flag and its choices.
    let entry = std::mem::size_of::<(
        fsl_replay::ProbabilityProductKey,
        (Option<bool>, Vec<Vec<Edge>>),
    )>();
    let root = key(&first, meter, storage)?;
    reserve(
        meter,
        storage,
        root.len()
            .checked_mul(2)
            .and_then(|bytes| bytes.checked_add(pair))
            .and_then(|bytes| bytes.checked_add(label))
            .ok_or_else(too_many)?,
    )?;
    let mut pending = VecDeque::from([(root.clone(), first)]);
    let mut seen = BTreeSet::from([root]);
    let mut graph = BTreeMap::new();
    let mut edges = 0_usize;
    while let Some((label_bytes, state)) = pending.pop_front() {
        stopped(cancel)?;
        tick(cancel, meter)?;
        let actions = {
            let mut admission =
                ProbabilityKeyAdmission::new(meter, storage, ceilings.storage_bytes, cancel);
            system
                .actions_with_budget(&state, identity, &mut admission, cancel)
                .map_err(|error| Stop::Refused(admission.expansion_refusal(error)))?
                .map_err(|_| {
                    Stop::Refused(ProbabilityDocumentError::Build(Box::new(
                        ExactProbBuildIssue::UndecidedSuccessor,
                    )))
                })?
        };
        let mut distributions = Vec::with_capacity(actions.len());
        for action in actions {
            stopped(cancel)?;
            let mut distribution = Vec::with_capacity(action.draws.len());
            for draw in action.draws {
                stopped(cancel)?;
                if draw.probability.is_zero() {
                    continue;
                }
                let [(_, successor)] =
                    <[_; 1]>::try_from(draw.successors).map_err(|_| Stop::NotNative)?;
                distribution.push((draw.probability, successor));
            }
            distributions.push(distribution);
        }
        if distributions.is_empty() {
            reserve(meter, storage, entry)?;
            graph.insert(
                label_bytes,
                Node {
                    successors: Vec::new(),
                },
            );
            continue;
        }
        reserve(
            meter,
            storage,
            distributions
                .len()
                .checked_mul(std::mem::size_of::<Vec<Edge>>())
                .ok_or_else(too_many)?,
        )?;
        let mut successors = Vec::with_capacity(distributions.len());
        for distribution in distributions {
            stopped(cancel)?;
            let mut choice = Vec::new();
            for (probability, successor) in distribution {
                stopped(cancel)?;
                let target = key(&successor, meter, storage)?;
                edges = edges.checked_add(1).ok_or_else(too_many)?;
                if edges > ceilings.edges {
                    return Err(limit(ProbabilityDocumentLimit::Edges, ceilings.edges));
                }
                reserve(
                    meter,
                    storage,
                    target
                        .len()
                        .checked_add(std::mem::size_of::<Edge>())
                        .ok_or_else(too_many)?,
                )?;
                if !seen.contains(&target) {
                    if seen.len() >= ceilings.states {
                        return Err(limit(ProbabilityDocumentLimit::States, ceilings.states));
                    }
                    reserve(
                        meter,
                        storage,
                        target
                            .len()
                            .checked_add(label)
                            .and_then(|bytes| bytes.checked_add(pair))
                            .ok_or_else(too_many)?,
                    )?;
                    seen.insert(target.clone());
                    pending.push_back((target.clone(), successor));
                }
                choice.push(Edge {
                    target,
                    probability,
                });
            }
            successors.push(choice);
        }
        reserve(meter, storage, entry)?;
        // The scheduled action of each choice, retained beside the state.
        let hints = successors
            .len()
            .saturating_mul(std::mem::size_of::<Option<fsl_replay::Schedule>>())
            .saturating_add(std::mem::size_of::<(
                fsl_replay::ProbabilityProductKey,
                Vec<Option<fsl_replay::Schedule>>,
            )>())
            .saturating_add(label_bytes.len());
        reserve(meter, storage, hints)?;
        graph.insert(label_bytes, Node { successors });
    }
    Ok(graph)
}

/// Kahn's order over positive-probability edges: `true` when every state is
/// ordered, `false` when a cycle leaves some unordered.
fn has_topological_order(
    graph: &BTreeMap<Vec<u8>, Node>,
    cancel: &Cancel,
) -> Result<bool, ProbabilityDocumentError> {
    let mut indegree: BTreeMap<&[u8], usize> = BTreeMap::new();
    for key in graph.keys() {
        stopped(cancel)?;
        indegree.insert(key, 0);
    }
    for node in graph.values() {
        for edge in node.successors.iter().flatten() {
            stopped(cancel)?;
            let count = indegree
                .get_mut(edge.target.as_slice())
                .ok_or(ProbabilityDocumentError::Malformed)?;
            *count = count
                .checked_add(1)
                .ok_or(ProbabilityDocumentError::Malformed)?;
        }
    }
    let mut ready: VecDeque<&[u8]> = indegree
        .iter()
        .filter(|(_, degree)| **degree == 0)
        .map(|(key, _)| *key)
        .collect();
    let mut ordered = 0_usize;
    while let Some(key) = ready.pop_front() {
        stopped(cancel)?;
        ordered += 1;
        let node = graph.get(key).ok_or(ProbabilityDocumentError::Malformed)?;
        for edge in node.successors.iter().flatten() {
            stopped(cancel)?;
            let count = indegree
                .get_mut(edge.target.as_slice())
                .ok_or(ProbabilityDocumentError::Malformed)?;
            *count = count
                .checked_sub(1)
                .ok_or(ProbabilityDocumentError::Malformed)?;
            if *count == 0 {
                ready.push_back(edge.target.as_slice());
            }
        }
    }
    Ok(ordered == graph.len())
}
