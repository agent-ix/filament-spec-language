// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-875: an `on each` reachability claim settled instance by instance.
//!
//! Every instance of the claim's trigger binder is read over its own phase
//! graph: the model graph from one initial state, each state in the phase
//! `waiting` (the guard has not yet held) or `active` (the guard held at or
//! before the state). An instance is read from its first activating position
//! and conditioned on activating (FR-196 "Conditioned readings"), so its
//! value is `Pr(eventually target and activated) / Pr(activated)` and an
//! instance with `Pr(activated) = 0` holds vacuously.
//!
//! The certificate is the FR-201 `conditional` certificate in FSpec FR-412's
//! spelling: mode `ratio` with an `exact` numerator and denominator part, or
//! mode `vacuous` when no instance activates. The checker rebuilds every
//! phase graph from the checked subject with its own graph code (the
//! `rebuilt` section below) and verifies each row against its successors;
//! neither part is trusted from the document.
//!
//! Known refusals (settled `unsupported`, never a verdict): the reset
//! construction optimum under every scheduler or a workload with free delays,
//! statistical evidence, a cyclic phase graph, a form other than unbounded
//! `eventually`, timed claims and fairness sets.

use super::*;
use filament_semantic_value::model_transition::ModelTransition;
use fsl_eval::simulation::model::{ScheduledIdentity, TransitionId, WeightedStep};
use fsl_semantics::check::{ActivationGuard, ClaimActivation, StatePredicate};
use ix_trace_rs::implements;
use std::cell::RefCell;
use std::cmp::Ordering;
use std::collections::BinaryHeap;

pub(super) const PROFILE: &str = "filament.probability-objective/on-each-reachability/v1";
pub(super) const WINDOW_PROFILE: &str = "filament.probability-objective/on-each-timed-window/v1";

/// One first activation's inner FR-921 timed-window certificate.
#[derive(Clone, Debug)]
pub struct OnEachWindowActivation {
    /// The complete prefix-product key at first activation.
    pub key: ProbabilityProductKey,
    /// The initial state key of this activation's inner timed-window product.
    pub window_initial: ProbabilityProductKey,
    /// The independently checked FR-921 timed-window document.
    pub document: Vec<u8>,
}

/// The chosen reset-process action at one waiting product state.
#[derive(Clone, Debug)]
pub struct OnEachWindowResetPolicy {
    /// The waiting product state.
    pub state: ProbabilityProductKey,
    /// Index of the selected action in the reset process's canonical action
    /// order at this state.
    pub choice: u32,
    /// Canonical action bytes; `['reset']` names the FR-196 reset action.
    pub action: Vec<u8>,
}

/// Exact reset-process value and the proper memoryless policy attaining it.
#[derive(Clone, Debug)]
pub struct OnEachWindowReset {
    /// The exact conditioned optimum for this initial-state/instance pair.
    pub value: Option<filament_exact::Rational>,
    /// Exact Bellman values for every state in the reset process.
    pub values: Vec<ExactProbabilityValue>,
    /// The proper policy's selected action at every waiting state.
    pub policy: Vec<OnEachWindowResetPolicy>,
    /// Progress rank for every waiting state under the selected policy.
    pub ranking: Vec<(ProbabilityProductKey, u64)>,
}

/// One initial state and one `on each` instance's prefix proof and windows.
#[derive(Clone, Debug)]
pub struct OnEachWindowRoot {
    /// Position of the checked model initial state in canonical source order.
    pub initial_index: u32,
    /// The complete prefix product key at the initial state.
    pub initial: ProbabilityProductKey,
    /// The claim's `over` binding, if present.
    pub over: Option<ObjectReference>,
    /// The exact `on each` instance identity.
    pub instance: ObjectReference,
    /// Inner documents keyed by each first activating product state.
    pub activations: Vec<OnEachWindowActivation>,
    /// FR-196's reset-process certificate for this initial state and instance.
    pub reset: OnEachWindowReset,
}

/// An independently checkable `on each` timed-window envelope.
#[derive(Clone, Debug)]
pub struct OnEachWindowDocument {
    /// The obligation this certificate settles.
    pub identity: ObligationIdentity,
    /// One prefix certificate for each initial-state and instance pair.
    pub roots: Vec<OnEachWindowRoot>,
}

#[derive(Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
struct WireOnEachWindow {
    identity: WireIdentity,
    objective: WireProfile,
    kind: String,
    roots: Vec<WireWindowRoot>,
}

#[derive(Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
struct WireWindowRoot {
    initial_index: u32,
    initial: String,
    over: Option<String>,
    instance: String,
    activations: Vec<WireWindowActivation>,
    reset: WireWindowReset,
}

#[derive(Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
struct WireWindowActivation {
    key: String,
    window_initial: String,
    document: String,
}

#[derive(Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
struct WireWindowReset {
    value: Option<WireRational>,
    values: Vec<WireValue>,
    policy: Vec<WireWindowResetPolicy>,
    ranking: Vec<WireRank>,
}

#[derive(Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
struct WireWindowResetPolicy {
    state: String,
    choice: u32,
    action: String,
}

/// Write a canonical on-each timed-window envelope.
#[implements("FR-204-AC-57")]
pub fn write_on_each_window_document(
    document: &OnEachWindowDocument,
    limits: ProbabilityDocumentLimits,
    cancel: &Cancel,
) -> Result<Vec<u8>, ProbabilityDocumentError> {
    poll(cancel)?;
    let mut roots = document
        .roots
        .iter()
        .map(|root| {
            let mut activation_rows = root.activations.iter().collect::<Vec<_>>();
            activation_rows.sort_by(|left, right| left.key.cmp(&right.key));
            let activations = activation_rows
                .into_iter()
                .map(|activation| {
                    Ok(WireWindowActivation {
                        key: URL_SAFE_NO_PAD.encode(activation.key.as_bytes()),
                        window_initial: URL_SAFE_NO_PAD
                            .encode(activation.window_initial.as_bytes()),
                        document: URL_SAFE_NO_PAD.encode(&activation.document),
                    })
                })
                .collect::<Result<Vec<_>, ProbabilityDocumentError>>()?;
            Ok(WireWindowRoot {
                initial_index: root.initial_index,
                initial: URL_SAFE_NO_PAD.encode(root.initial.as_bytes()),
                over: root
                    .over
                    .as_ref()
                    .map(fsl_eval::simulation::model::reference_canonical_text)
                    .transpose()
                    .map_err(|_| ProbabilityDocumentError::Malformed)?,
                instance: fsl_eval::simulation::model::reference_canonical_text(&root.instance)
                    .map_err(|_| ProbabilityDocumentError::Malformed)?,
                activations,
                reset: WireWindowReset {
                    value: root.reset.value.as_ref().map(|value| WireRational {
                        numerator: value.numerator().as_big().to_string(),
                        denominator: value.denominator().as_big().to_string(),
                    }),
                    values: {
                        let mut rows = root.reset.values.iter().collect::<Vec<_>>();
                        rows.sort_by(|left, right| left.state.cmp(&right.state));
                        rows.into_iter()
                            .map(|row| WireValue {
                                state: URL_SAFE_NO_PAD.encode(row.state.as_bytes()),
                                value: WireRational {
                                    numerator: row.value.numerator().as_big().to_string(),
                                    denominator: row.value.denominator().as_big().to_string(),
                                },
                            })
                            .collect()
                    },
                    policy: {
                        let mut rows = root.reset.policy.iter().collect::<Vec<_>>();
                        rows.sort_by(|left, right| left.state.cmp(&right.state));
                        rows.into_iter()
                            .map(|row| WireWindowResetPolicy {
                                state: URL_SAFE_NO_PAD.encode(row.state.as_bytes()),
                                choice: row.choice,
                                action: URL_SAFE_NO_PAD.encode(&row.action),
                            })
                            .collect()
                    },
                    ranking: {
                        let mut rows = root.reset.ranking.iter().collect::<Vec<_>>();
                        rows.sort_by(|left, right| left.0.cmp(&right.0));
                        rows.into_iter()
                            .map(|(state, rank)| WireRank {
                                state: URL_SAFE_NO_PAD.encode(state.as_bytes()),
                                rank: *rank,
                            })
                            .collect()
                    },
                },
            })
        })
        .collect::<Result<Vec<_>, ProbabilityDocumentError>>()?;
    roots.sort_by(|left, right| {
        left.initial_index
            .cmp(&right.initial_index)
            .then_with(|| left.initial.cmp(&right.initial))
            .then_with(|| left.over.cmp(&right.over))
            .then_with(|| left.instance.cmp(&right.instance))
    });
    if roots.windows(2).any(|pair| {
        pair[0].initial_index == pair[1].initial_index
            && pair[0].initial == pair[1].initial
            && pair[0].over == pair[1].over
            && pair[0].instance == pair[1].instance
    }) {
        return Err(ProbabilityDocumentError::Malformed);
    }
    let wire = WireOnEachWindow {
        identity: WireIdentity {
            node_id: serde_json::value::to_raw_value(
                &fsl_foundation::node_wire::node_key_to_json(document.identity.node())
                    .map_err(|_| ProbabilityDocumentError::Unsupported)?,
            )
            .map_err(|_| ProbabilityDocumentError::Unsupported)?,
            model: document
                .identity
                .model()
                .map(|model| model.as_str().to_owned()),
            ordinal: document.identity.ordinal(),
        },
        objective: WireProfile {
            profile: WINDOW_PROFILE.to_owned(),
            optimization: "workload".to_owned(),
        },
        kind: "timed-windows".to_owned(),
        roots,
    };
    canonical(&wire, limits.bytes)
}

type Key = ProbabilityProductKey;

/// One positive-probability step of an instance's phase graph.
#[derive(Clone)]
struct Edge {
    to: Key,
    probability: Rational,
    action: ScheduledIdentity,
    transition: ModelTransition,
    draw: Vec<filament_exact::Value>,
}

/// One state of an instance's phase graph.
struct WalkState {
    /// The activation guard has held at or before this state.
    active: bool,
    /// `Some(true)` for an active state at the target, `Some(false)` for a
    /// state with no successor, `None` for a state with successors.
    terminal: Option<bool>,
    edges: Vec<Edge>,
}

/// The phase graph of one instance from one initial state.
struct Walk {
    root: Key,
    states: BTreeMap<Key, WalkState>,
    models: BTreeMap<Key, ModelSimState>,
}

/// The first undefined guard or target read reached while walking an
/// instance's phase graph.
struct UndefinedRead {
    cause: fsl_eval::temporal::UndefinedCause,
    state: ModelSimState,
    product_state: Key,
    root: Key,
    locus: crate::UndefinedLocus,
    trail: Vec<(Edge, ModelSimState)>,
}

enum WalkOutcome {
    Complete(Walk),
    Undefined(Box<UndefinedRead>),
}

enum RootsOutcome {
    Complete(Vec<Root>),
    Undefined(Box<ProbabilityUndefinedWitness>),
}

/// One instance read from one initial state.
struct Root {
    over: Option<(ModelInstance, ObjectReference)>,
    reference: ObjectReference,
    start: ModelSimState,
    walk: Walk,
}

/// The entry's `binding` and `instance` members (FR-741 "Binding"): the
/// `over` object, null when the claim has no `over` parameter, and the
/// `on each` object, each as its written reference.
#[implements("FR-125-AC-9")]
fn entry_binding(
    over: Option<&(ModelInstance, ObjectReference)>,
    instance: &ObjectReference,
) -> (Option<ObjectReference>, ObjectReference) {
    (
        over.map(|(_, reference)| reference.clone()),
        instance.clone(),
    )
}

/// The limits one item spends across every instance's graph.
#[derive(Default)]
struct Spent {
    states: usize,
    edges: usize,
    storage: u64,
}

impl Spent {
    fn state(
        &mut self,
        key: &Key,
        limits: ProbabilityDocumentLimits,
    ) -> Result<(), ProbabilityDocumentError> {
        self.states = self.states.saturating_add(1);
        if self.states > limits.states {
            return Err(ExactProbabilityGraphError::LimitReached.into());
        }
        let actual = self
            .storage
            .saturating_add(u64::try_from(key.as_bytes().len()).unwrap_or(u64::MAX));
        if actual > limits.storage_bytes {
            return Err(exceeded(
                ProbabilityDocumentLimit::StorageBytes,
                limits.storage_bytes,
                actual,
            ));
        }
        self.storage = actual;
        Ok(())
    }

    fn edge(&mut self, limits: ProbabilityDocumentLimits) -> Result<(), ProbabilityDocumentError> {
        self.edges = self.edges.saturating_add(1);
        if self.edges > limits.edges {
            return Err(ExactProbabilityGraphError::EdgeLimitReached.into());
        }
        Ok(())
    }
}

struct Subject<'a> {
    claim: &'a CheckedProbabilisticClaim,
    guard: Option<ActivationGuard<'a>>,
    target: &'a fsl_semantics::check::CheckedPredicate,
    bound: &'a Bound,
    workload: &'a Workload,
    instance_type: &'a filament_exact::ValueType,
}

/// The `on each` claim `item` names among `claims`, which must be the
/// subject's own claims.
fn each_claim<'a>(
    system: &ModelSystem<'_>,
    claims: &'a [CheckedProbabilisticClaim],
    item: &ObligationIdentity,
    cancel: &Cancel,
) -> Result<&'a CheckedProbabilisticClaim, ProbabilityDocumentError> {
    if !crate::probability_certificate::claims_match_evaluator(system, claims) {
        return Err(ProbabilityDocumentError::IdentityMismatch);
    }
    let claim = bind_claim(claims, item, cancel)?;
    if !matches!(claim.activation, ClaimActivation::Each { .. }) {
        return Err(ProbabilityDocumentError::Unsupported);
    }
    Ok(claim)
}

fn subject<'a>(
    system: &ModelSystem<'a>,
    claims: &'a [CheckedProbabilisticClaim],
    item: &ObligationIdentity,
    cancel: &Cancel,
) -> Result<Subject<'a>, ProbabilityDocumentError> {
    admit(system, each_claim(system, claims, item, cancel)?)
}

/// The `on-each-reachability/v1` profile's admission of `claim` (FR-875
/// "Profile boundary"): anything outside it is `Unsupported`.
fn admit<'a>(
    system: &ModelSystem<'a>,
    claim: &'a CheckedProbabilisticClaim,
) -> Result<Subject<'a>, ProbabilityDocumentError> {
    use fsl_eval::simulation::model::{TimedSubjectRefusal, TimedSystem};
    let ProbForm::Reach {
        bound,
        target: ReachTarget::Eventually(target),
    } = &claim.form
    else {
        return Err(ProbabilityDocumentError::Unsupported);
    };
    let ClaimActivation::Each { value_type, .. } = &claim.activation else {
        return Err(ProbabilityDocumentError::Unsupported);
    };
    if !claim.fairness.is_empty()
        || fsl_semantics::check::TemporalProfile::from_identity(claim.profile.identity())
            != Some(fsl_semantics::check::TemporalProfile::InfiniteTrace)
        || !matches!(
            TimedSystem::for_subject(system, &claim.subject),
            Err(TimedSubjectRefusal::NoTimedModel { .. })
        )
    {
        return Err(ProbabilityDocumentError::Unsupported);
    }
    let workload = claim_workload(system, claim)?.ok_or(ProbabilityDocumentError::Unsupported)?;
    Ok(Subject {
        claim,
        guard: claim.activation.guard(),
        target,
        bound,
        workload,
        instance_type: value_type,
    })
}

#[implements("FR-125-AC-9")]
fn instances_of(
    system: &ModelSystem<'_>,
    value_type: &filament_exact::ValueType,
) -> Result<Vec<(ModelInstance, ObjectReference)>, ProbabilityDocumentError> {
    let filament_exact::ValueType::Reference(object) = value_type else {
        return Err(ExactProbabilityGraphError::UnsupportedBinding.into());
    };
    // FR-125 "Instancing": the one derivation. A claim with no instance is
    // settled by `instancing_outcome` before any route reads its instances.
    system
        .instances(value_type)
        .map_err(instance_graph_error)?
        .into_iter()
        .map(|instance| {
            let reference = system
                .written_reference(object.clone(), &instance)
                .map_err(|_| ExactProbabilityGraphError::ExpansionRefused)?;
            Ok((instance, reference))
        })
        .collect()
}

fn holds<P: StatePredicate>(
    system: &ModelSystem<'_>,
    state: &ModelSimState,
    predicate: &P,
    over: Option<&ObjectReference>,
    instance: &ObjectReference,
    cancel: &Cancel,
) -> Result<bool, ProbabilityDocumentError> {
    use fsl_eval::simulation::model::PredicateReading;
    let readings = system.state_predicates_bound_with_cancel(
        state,
        &[(
            predicate,
            over,
            vec![filament_exact::Value::Reference(instance.clone())],
        )],
        cancel,
    );
    poll(cancel)?;
    let reading = readings
        .map_err(|stop| {
            ProbabilityDocumentError::Build(Box::new(crate::ExactProbBuildIssue::Expansion(stop)))
        })?
        .pop()
        .ok_or(ProbabilityDocumentError::Malformed)?;
    match reading {
        PredicateReading::True => Ok(true),
        PredicateReading::False => Ok(false),
        PredicateReading::Undefined { cause, .. } => {
            Err(ProbabilityDocumentError::UndefinedPredicate(cause))
        }
        PredicateReading::Refused(outcome) => Err(ProbabilityDocumentError::Build(Box::new(
            crate::ExactProbBuildIssue::Predicate(outcome),
        ))),
    }
}

/// The product key of `state` in `phase` for one instance.
fn phase_key(
    system: &ModelSystem<'_>,
    over: Option<&ObjectReference>,
    instance: &ObjectReference,
    state: &ModelSimState,
    phase: ActivationPhase,
    limits: ProbabilityDocumentLimits,
    cancel: &Cancel,
) -> Result<Key, ProbabilityDocumentError> {
    let io = ProbabilityDocumentIoLimits {
        bytes: limits.bytes,
        storage_bytes: limits.storage_bytes,
    };
    let (model, _) = system
        .state_key(
            state,
            filament_semantic_value::identity_limits::IdentityLimits::default(),
        )
        .map_err(|_| ProbabilityDocumentError::Malformed)?;
    ProbabilityProductKey::for_model_state_with_limits(over, &model, io, cancel)
        .and_then(|key| key.with_activation(instance, phase, io, cancel))
}

fn phase_of(active: bool) -> ActivationPhase {
    if active {
        ActivationPhase::Active
    } else {
        ActivationPhase::Waiting
    }
}

/// The positive-probability steps of `state` under the workload; none for a
/// state that only stutters.
fn moves(
    system: &ModelSystem<'_>,
    state: &ModelSimState,
    workload: &Workload,
    cancel: &Cancel,
) -> Result<Vec<WeightedStep>, ProbabilityDocumentError> {
    use fsl_eval::simulation::model::Unsteppable;
    let stepped = system.weighted_steps_with_cancel(state, workload, cancel);
    poll(cancel)?;
    let steps = stepped
        .map_err(|stop| {
            ProbabilityDocumentError::Build(Box::new(crate::ExactProbBuildIssue::Expansion(stop)))
        })?
        .map_err(|stop| {
            ProbabilityDocumentError::Build(Box::new(match stop {
                Unsteppable::NotMarkov(cause) => crate::ExactProbBuildIssue::NotMarkov(cause),
                Unsteppable::UndecidedSuccessor(_) => {
                    crate::ExactProbBuildIssue::UndecidedSuccessor
                }
            }))
            .retain_reference_output(system, cancel)
        })?;
    if steps
        .iter()
        .any(|step| matches!(step.transition, TransitionId::Stutter))
    {
        return if steps.len() == 1 {
            Ok(Vec::new())
        } else {
            Err(ProbabilityDocumentError::Unsupported)
        };
    }
    Ok(steps
        .into_iter()
        .filter(|step| step.probability != rational(0))
        .collect())
}

#[implements("FR-875-AC-9", "FR-875-AC-10")]
fn walk(
    system: &ModelSystem<'_>,
    subject: &Subject<'_>,
    start: &ModelSimState,
    binding: (Option<&ObjectReference>, &ObjectReference),
    limits: ProbabilityDocumentLimits,
    spent: &mut Spent,
    cancel: &Cancel,
) -> Result<WalkOutcome, ProbabilityDocumentError> {
    let (over, instance) = binding;
    let key = |state: &ModelSimState, active: bool| {
        phase_key(
            system,
            over,
            instance,
            state,
            phase_of(active),
            limits,
            cancel,
        )
    };
    let activates = |state: &ModelSimState| match &subject.guard {
        Some(guard) => holds(system, state, guard, over, instance, cancel),
        None => Ok(true),
    };
    let first = match activates(start) {
        Ok(first) => first,
        Err(ProbabilityDocumentError::UndefinedPredicate(cause)) => {
            let root = key(start, false)?;
            spent.state(&root, limits)?;
            return Ok(WalkOutcome::Undefined(Box::new(UndefinedRead {
                cause,
                state: start.clone(),
                product_state: root.clone(),
                root,
                locus: crate::UndefinedLocus::Activation,
                trail: Vec::new(),
            })));
        }
        Err(error) => return Err(error),
    };
    let root = key(start, first)?;
    spent.state(&root, limits)?;
    let mut states = BTreeMap::new();
    let mut models = BTreeMap::from([(root.clone(), start.clone())]);
    let mut seen = BTreeSet::from([root.clone()]);
    let mut parents = BTreeMap::<Key, (Key, usize)>::new();
    let mut pending = VecDeque::from([(root.clone(), start.clone(), first)]);
    while let Some((at, state, active)) = pending.pop_front() {
        poll(cancel)?;
        if active {
            match holds(system, &state, subject.target, over, instance, cancel) {
                Ok(true) => {
                    states.insert(
                        at,
                        WalkState {
                            active,
                            terminal: Some(true),
                            edges: Vec::new(),
                        },
                    );
                    continue;
                }
                Ok(false) => {}
                Err(ProbabilityDocumentError::UndefinedPredicate(cause)) => {
                    let trail = walk_path(&root, &at, &parents, &states, &models)?;
                    return Ok(WalkOutcome::Undefined(Box::new(UndefinedRead {
                        cause,
                        state,
                        product_state: at,
                        root,
                        locus: crate::UndefinedLocus::ClaimPredicate(crate::ClaimPredicate::Target),
                        trail,
                    })));
                }
                Err(error) => return Err(error),
            }
        }
        let steps = moves(system, &state, subject.workload, cancel)?;
        if steps.is_empty() {
            states.insert(
                at,
                WalkState {
                    active,
                    terminal: Some(false),
                    edges: Vec::new(),
                },
            );
            continue;
        }
        let mut edges = Vec::with_capacity(steps.len());
        for step in steps {
            poll(cancel)?;
            let (TransitionId::Operation(transition), Some(action)) =
                (step.transition, step.identity)
            else {
                return Err(ProbabilityDocumentError::Malformed);
            };
            let edge = Edge {
                to: key(&step.post, active)?,
                probability: step.probability,
                action,
                transition,
                draw: step.random,
            };
            let next_active = if active {
                true
            } else {
                match activates(&step.post) {
                    Ok(active) => active,
                    Err(ProbabilityDocumentError::UndefinedPredicate(cause)) => {
                        let product_state = key(&step.post, false)?;
                        spent.edge(limits)?;
                        spent.state(&product_state, limits)?;
                        let trail = walk_path(&root, &at, &parents, &states, &models)?
                            .into_iter()
                            .chain([(edge, step.post.clone())])
                            .collect();
                        return Ok(WalkOutcome::Undefined(Box::new(UndefinedRead {
                            cause,
                            state: step.post.clone(),
                            product_state,
                            root,
                            locus: crate::UndefinedLocus::Activation,
                            trail,
                        })));
                    }
                    Err(error) => return Err(error),
                }
            };
            let to = key(&step.post, next_active)?;
            spent.edge(limits)?;
            let mut edge = edge;
            edge.to = to.clone();
            if seen.insert(to.clone()) {
                spent.state(&to, limits)?;
                models.insert(to.clone(), step.post.clone());
                parents.insert(to.clone(), (at.clone(), edges.len()));
                pending.push_back((to.clone(), step.post, next_active));
            }
            edges.push(Edge { to, ..edge });
        }
        states.insert(
            at,
            WalkState {
                active,
                terminal: None,
                edges,
            },
        );
    }
    Ok(WalkOutcome::Complete(Walk {
        root,
        states,
        models,
    }))
}

/// Reconstruct one shortest path from the root without copying a trail into
/// every queued state. `parents` indexes the edge in the already stored
/// predecessor row.
fn walk_path(
    root: &Key,
    target: &Key,
    parents: &BTreeMap<Key, (Key, usize)>,
    states: &BTreeMap<Key, WalkState>,
    models: &BTreeMap<Key, ModelSimState>,
) -> Result<Vec<(Edge, ModelSimState)>, ProbabilityDocumentError> {
    let mut path = Vec::new();
    let mut at = target.clone();
    while &at != root {
        let Some((parent, index)) = parents.get(&at) else {
            return Err(ProbabilityDocumentError::Malformed);
        };
        let Some(edge) = states.get(parent).and_then(|state| state.edges.get(*index)) else {
            return Err(ProbabilityDocumentError::Malformed);
        };
        let Some(post) = models.get(&edge.to) else {
            return Err(ProbabilityDocumentError::Malformed);
        };
        path.push((edge.clone(), post.clone()));
        at = parent.clone();
    }
    path.reverse();
    Ok(path)
}

/// The instance set of an `on each` claim (FR-875 "Instances"): its initial
/// states, `over` instances (one `None` without an `over` parameter) and
/// activation objects, each expanded once.
struct Instances {
    initials: Vec<ModelSimState>,
    overs: Vec<Option<(ModelInstance, ObjectReference)>>,
    each: Vec<(ModelInstance, ObjectReference)>,
}

impl Instances {
    /// Read the populations only; the claim's profile is not consulted.
    fn of(
        system: &ModelSystem<'_>,
        claim: &CheckedProbabilisticClaim,
    ) -> Result<Self, ProbabilityDocumentError> {
        let ClaimActivation::Each { value_type, .. } = &claim.activation else {
            return Err(ProbabilityDocumentError::Unsupported);
        };
        let overs = match &claim.over {
            None => vec![None],
            Some(over) => instances_of(system, &over.value_type)?
                .into_iter()
                .map(Some)
                .collect(),
        };
        Ok(Self {
            initials: system.initial(),
            overs,
            each: instances_of(system, value_type)?,
        })
    }
}

#[implements("FR-875-AC-9", "FR-875-AC-10")]
fn roots(
    system: &ModelSystem<'_>,
    subject: &Subject<'_>,
    limits: ProbabilityDocumentLimits,
    cancel: &Cancel,
) -> Result<RootsOutcome, ProbabilityDocumentError> {
    let instances = Instances::of(system, subject.claim)?;
    roots_over(system, subject, &instances, limits, cancel)
}

#[implements("FR-875-AC-9", "FR-875-AC-10")]
fn roots_over(
    system: &ModelSystem<'_>,
    subject: &Subject<'_>,
    instances: &Instances,
    limits: ProbabilityDocumentLimits,
    cancel: &Cancel,
) -> Result<RootsOutcome, ProbabilityDocumentError> {
    let mut spent = Spent::default();
    let mut found = Vec::new();
    for start in &instances.initials {
        for over in &instances.overs {
            for (_, reference) in &instances.each {
                let walked = walk(
                    system,
                    subject,
                    start,
                    (over.as_ref().map(|(_, reference)| reference), reference),
                    limits,
                    &mut spent,
                    cancel,
                )?;
                let walk = match walked {
                    WalkOutcome::Complete(walk) => walk,
                    WalkOutcome::Undefined(read) => {
                        let item = crate::probability_certificate::probabilistic_claim_identity(
                            subject.claim,
                        )
                        .map_err(|_| ProbabilityDocumentError::Malformed)?;
                        return Ok(RootsOutcome::Undefined(Box::new(undefined_witness(
                            system,
                            &item,
                            start,
                            over.as_ref().map(|(_, reference)| reference.clone()),
                            reference.clone(),
                            *read,
                        )?)));
                    }
                };
                found.push(Root {
                    over: over.clone(),
                    reference: reference.clone(),
                    start: start.clone(),
                    walk,
                });
            }
        }
    }
    Ok(RootsOutcome::Complete(found))
}

#[implements("FR-875-AC-9", "FR-875-AC-10")]
fn undefined_witness(
    system: &ModelSystem<'_>,
    item: &ObligationIdentity,
    start: &ModelSimState,
    over: Option<ObjectReference>,
    instance: ObjectReference,
    read: UndefinedRead,
) -> Result<ProbabilityUndefinedWitness, ProbabilityDocumentError> {
    let position = u64::try_from(read.trail.len()).unwrap_or(u64::MAX);
    let state_key = system
        .state_key(
            &read.state,
            filament_semantic_value::identity_limits::IdentityLimits::default(),
        )
        .map_err(|_| ProbabilityDocumentError::Malformed)?
        .1;
    let steps = read
        .trail
        .into_iter()
        .map(|(edge, post)| {
            let schedule = crate::Schedule::of(system, &edge.action)
                .map_err(|_| ProbabilityDocumentError::Malformed)?;
            Ok(ProbabilityWitnessStep {
                choice: crate::ProductAction::Identity(schedule),
                action: Some(edge.action),
                transition: Some(edge.transition),
                draw: Some(edge.draw),
                post,
                post_key: edge.to,
                resolved: None,
                elapsed: rational(0),
            })
        })
        .collect::<Result<Vec<_>, ProbabilityDocumentError>>()?;
    Ok(ProbabilityUndefinedWitness {
        path: ProbabilisticCounterexample {
            item: item.clone(),
            binding: over,
            instance: Some(instance),
            initial: start.clone(),
            initial_key: read.root,
            scheduler: Vec::new(),
            paths: vec![ProbabilityWitnessPath { steps }],
            subsystem: None,
        },
        evaluation: crate::UndefinedEvaluation {
            site: crate::UndefinedSite {
                position,
                state_key,
                locus: read.locus,
                transition: None,
                time: None,
            },
            cause: read.cause,
        },
        product_state: read.product_state,
    })
}

#[derive(Clone, Copy)]
enum Part {
    Numerator,
    Denominator,
}

struct Arith<'a> {
    meter: &'a mut filament_exact::Meter,
    cancel: &'a Cancel,
    limits: ProbabilityDocumentLimits,
}

impl Arith<'_> {
    fn apply(
        &mut self,
        operation: filament_exact::RationalArithmetic<'_>,
    ) -> Result<Rational, ProbabilityDocumentError> {
        let value = arithmetic(operation, self.meter, self.cancel)?;
        check_scalar(&value, self.limits)?;
        Ok(value)
    }

    /// The value a state must have when each successor has the value
    /// `value` gives it.
    fn expected<'k>(
        &mut self,
        active: bool,
        terminal: Option<bool>,
        edges: impl Iterator<Item = (&'k Key, &'k Rational)>,
        part: Part,
        value: &dyn Fn(&Key) -> Result<Rational, ProbabilityDocumentError>,
    ) -> Result<Rational, ProbabilityDocumentError> {
        match (part, active, terminal) {
            (Part::Denominator, true, _) | (Part::Numerator, true, Some(true)) => Ok(rational(1)),
            (_, _, Some(_)) => Ok(rational(0)),
            (_, _, None) => {
                let mut sum = rational(0);
                let mut mass = rational(0);
                for (target, probability) in edges {
                    let next = value(target)?;
                    let product = self.apply(filament_exact::RationalArithmetic::Multiply(
                        probability,
                        &next,
                    ))?;
                    sum = self.apply(filament_exact::RationalArithmetic::Add(&sum, &product))?;
                    mass =
                        self.apply(filament_exact::RationalArithmetic::Add(&mass, probability))?;
                }
                if mass != rational(1) {
                    return Err(ProbabilityDocumentError::Malformed);
                }
                Ok(sum)
            }
        }
    }
}

/// Successors before predecessors. A cycle has no ordering and is refused:
/// the rows below are the unique solution only on an acyclic graph.
fn postorder<'a>(
    walk: &'a Walk,
    cancel: &Cancel,
) -> Result<Vec<&'a Key>, ProbabilityDocumentError> {
    let mut order = Vec::with_capacity(walk.states.len());
    let mut done: BTreeSet<&Key> = BTreeSet::new();
    let mut open: BTreeSet<&Key> = BTreeSet::new();
    let mut stack: Vec<(&Key, usize)> = vec![(&walk.root, 0)];
    open.insert(&walk.root);
    while let Some((at, next)) = stack.pop() {
        poll(cancel)?;
        let state = walk
            .states
            .get(at)
            .ok_or(ProbabilityDocumentError::Malformed)?;
        match state.edges.get(next) {
            None => {
                open.remove(at);
                done.insert(at);
                order.push(at);
            }
            Some(edge) => {
                stack.push((at, next + 1));
                if open.contains(&edge.to) {
                    return Err(ExactProbabilityGraphError::Cycle.into());
                }
                if !done.contains(&edge.to) {
                    open.insert(&edge.to);
                    stack.push((&edge.to, 0));
                }
            }
        }
    }
    Ok(order)
}

type Rows = BTreeMap<Key, Rational>;

fn solve(
    roots: &[Root],
    arith: &mut Arith<'_>,
) -> Result<(Rows, Rows, BTreeMap<Key, u64>), ProbabilityDocumentError> {
    let mut numerator = Rows::new();
    let mut denominator = Rows::new();
    let mut heights: BTreeMap<Key, u64> = BTreeMap::new();
    let row = |rows: &Rows, target: &Key| {
        rows.get(target)
            .cloned()
            .ok_or(ProbabilityDocumentError::Malformed)
    };
    for root in roots {
        for key in postorder(&root.walk, arith.cancel)? {
            if numerator.contains_key(key) {
                continue;
            }
            let state = root
                .walk
                .states
                .get(key)
                .ok_or(ProbabilityDocumentError::Malformed)?;
            let upper = arith.expected(
                state.active,
                state.terminal,
                state.edges.iter().map(|edge| (&edge.to, &edge.probability)),
                Part::Numerator,
                &|target| row(&numerator, target),
            )?;
            let lower = arith.expected(
                state.active,
                state.terminal,
                state.edges.iter().map(|edge| (&edge.to, &edge.probability)),
                Part::Denominator,
                &|target| row(&denominator, target),
            )?;
            // Height rank: terminal 0, else one plus the largest successor.
            let height = if state.terminal.is_some() {
                0
            } else {
                let mut most = 0;
                for edge in &state.edges {
                    let next = heights
                        .get(&edge.to)
                        .ok_or(ProbabilityDocumentError::Malformed)?;
                    most = most.max(*next);
                }
                most + 1
            };
            heights.insert(key.clone(), height);
            numerator.insert(key.clone(), upper);
            denominator.insert(key.clone(), lower);
        }
    }
    Ok((numerator, denominator, heights))
}

/// A root's conditioned value, absent when it never activates.
fn conditioned(
    root: &Key,
    numerator: &Rows,
    denominator: &Rows,
    arith: &mut Arith<'_>,
) -> Result<Option<Rational>, ProbabilityDocumentError> {
    let (Some(upper), Some(lower)) = (numerator.get(root), denominator.get(root)) else {
        return Err(ProbabilityDocumentError::Malformed);
    };
    if *lower == rational(0) {
        return Ok(None);
    }
    arith
        .apply(filament_exact::RationalArithmetic::Divide(upper, lower))
        .map(Some)
}

fn meets(bound: &Bound, value: &Rational) -> bool {
    match bound {
        Bound::AtLeast(threshold) => value >= threshold,
        Bound::AtMost(threshold) => value <= threshold,
    }
}

fn rows_of(rows: &Rows) -> Vec<ExactProbabilityValue> {
    rows.iter()
        .map(|(state, value)| ExactProbabilityValue {
            state: state.clone(),
            value: value.clone(),
        })
        .collect()
}

/// What `on each` settles to.
pub enum OnEachOutcome {
    /// The subject has no initial state: `no-initial-state`, before
    /// `no-instance` (FSpec FR-361-AC-16).
    NoInitialState,
    /// The population has no instance (FR-875-AC-1).
    NoInstance,
    /// Every instance holds: the unchecked `conditional` certificate bytes.
    Holds {
        /// Canonical certificate document bytes.
        document: Vec<u8>,
    },
    /// The first instance in key order that fails, with its evidence.
    Fails {
        /// Unreplayed path-set evidence naming the instance.
        evidence: Box<ProbabilisticCounterexample>,
    },
    /// The first reachable guard or target read is undefined.
    Undefined {
        /// The path and failed read, awaiting independent replay.
        evidence: Box<ProbabilityUndefinedWitness>,
    },
}

/// Whether the `on each` claim `item` has an instance over `system`: an
/// initial state, an `over` instance when the claim has an `over` parameter,
/// and an object of the activation's type (FR-875 "Instances").
///
/// This reads only the populations, before the claim's profile is admitted,
/// so an empty instance set settles `no-instance` whatever the claim's form
/// or evidence kind.
///
/// No product graph is built, so no state or edge limit is reached.
///
/// # Errors
/// `claims` that are not the subject's own, a claim whose activation is not
/// `on each`, a population that has no universe or does not expand, or the
/// supplied cancellation.
/// What an `on each` claim's instances are (FR-125 "Instancing").
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum OnEachInstances {
    /// The subject has an initial state and the claim has an instance.
    Some,
    /// The subject has no initial state.
    NoInitialState,
    /// The subject has an initial state and the claim no instance.
    NoInstance,
}

/// Settle every instance of the `on each` claim `item` over `system`.
/// `max_paths` bounds a refutation's path set (`exact_prob.max_witness_paths`).
///
/// # Errors
/// An unsupported claim form or subject, a refused expansion or predicate,
/// the configured limits or the supplied cancellation.
pub(in crate::probability_certificate) fn on_each_outcome(
    system: &ModelSystem<'_>,
    claims: &[CheckedProbabilisticClaim],
    item: &ObligationIdentity,
    limits: ProbabilityDocumentLimits,
    max_paths: u64,
    cancel: &Cancel,
) -> Result<OnEachOutcome, ProbabilityDocumentError> {
    on_each_outcome_with_work_scope(system, claims, item, limits, max_paths, cancel, None)
}

/// [`on_each_outcome`] using the item's shared work allowance.
#[implements("FR-203-AC-29", "FR-875-AC-9", "FR-875-AC-10")]
pub(in crate::probability_certificate) fn on_each_outcome_with_work_scope(
    system: &ModelSystem<'_>,
    claims: &[CheckedProbabilisticClaim],
    item: &ObligationIdentity,
    limits: ProbabilityDocumentLimits,
    max_paths: u64,
    cancel: &Cancel,
    work: Option<&filament_exact::WorkScope>,
) -> Result<OnEachOutcome, ProbabilityDocumentError> {
    let claim = each_claim(system, claims, item, cancel)?;
    // No initial state, then no instance, settle before the profile is
    // admitted (FR-125 "Instancing", FR-875-AC-1).
    match super::super::instancing_outcome(system, claim)? {
        Some(super::super::ExactProbabilityCertificateCheck::NoInitialState) => {
            return Ok(OnEachOutcome::NoInitialState)
        }
        Some(_) => return Ok(OnEachOutcome::NoInstance),
        None => {}
    }
    let instances = Instances::of(system, claim)?;
    let subject = admit(system, claim)?;
    let found = match roots_over(system, &subject, &instances, limits, cancel)? {
        RootsOutcome::Complete(found) => found,
        RootsOutcome::Undefined(evidence) => return Ok(OnEachOutcome::Undefined { evidence }),
    };
    let mut meter = limits.accounting_meter_in_scope(cancel, work);
    let mut arith = Arith {
        meter: &mut meter,
        cancel,
        limits,
    };
    let (numerator, denominator, heights) = solve(&found, &mut arith)?;
    let ranking: Vec<(Key, u64)> = heights.into_iter().collect();
    let mut activating = false;
    for root in &found {
        let value = conditioned(&root.walk.root, &numerator, &denominator, &mut arith)?;
        activating |= value.is_some();
        if value
            .as_ref()
            .is_some_and(|value| !meets(subject.bound, value))
        {
            let evidence = evidence(system, root, subject.bound, item, max_paths, &mut arith)?;
            return Ok(OnEachOutcome::Fails {
                evidence: Box::new(evidence),
            });
        }
    }
    let document = if activating {
        encode(
            item,
            Some(Parts {
                numerator: &rows_of(&numerator),
                denominator: &rows_of(&denominator),
                ranking: &ranking,
            }),
            limits,
            cancel,
        )?
    } else {
        encode(item, None, limits, cancel)?
    };
    Ok(OnEachOutcome::Holds { document })
}

/// The keys from which an active state is reachable, the state itself
/// included.
fn activatable<'a>(
    walk: &'a Walk,
    cancel: &Cancel,
) -> Result<BTreeSet<&'a Key>, ProbabilityDocumentError> {
    let mut set: BTreeSet<&Key> = BTreeSet::new();
    for key in postorder(walk, cancel)? {
        let state = walk
            .states
            .get(key)
            .ok_or(ProbabilityDocumentError::Malformed)?;
        if state.active || state.edges.iter().any(|edge| set.contains(&edge.to)) {
            set.insert(key);
        }
    }
    Ok(set)
}

/// How a path ending at a state counts toward FSpec FR-413's two masses.
#[derive(Eq, PartialEq)]
enum Leaf {
    /// Activated, and the event is false (`>= θ`) or true (`<= θ`).
    Violating,
    /// No activating state is reachable from here.
    NotActivated,
    /// Activated and not violating: left out of the path set.
    Other,
}

fn leaf_of(bound: &Bound, state: &WalkState, activates: bool) -> Option<Leaf> {
    if !activates {
        return Some(Leaf::NotActivated);
    }
    if state.active && state.terminal.is_some() {
        let violating = match bound {
            Bound::AtLeast(_) => state.terminal == Some(false),
            Bound::AtMost(_) => state.terminal == Some(true),
        };
        return Some(if violating {
            Leaf::Violating
        } else {
            Leaf::Other
        });
    }
    None
}

/// FSpec FR-413: the evidence refutes when `V > (1 - θ) · (1 - N)` for
/// `>= θ` and `V > θ · (1 - N)` for `<= θ`, strictly.
fn refutes(
    bound: &Bound,
    violating: &Rational,
    not_activated: &Rational,
    arith: &mut Arith<'_>,
) -> Result<bool, ProbabilityDocumentError> {
    let rest = arith.apply(filament_exact::RationalArithmetic::Subtract(
        &rational(1),
        not_activated,
    ))?;
    let share = match bound {
        Bound::AtLeast(threshold) => arith.apply(filament_exact::RationalArithmetic::Subtract(
            &rational(1),
            threshold,
        ))?,
        Bound::AtMost(threshold) => threshold.clone(),
    };
    let goal = arith.apply(filament_exact::RationalArithmetic::Multiply(&share, &rest))?;
    Ok(*violating > goal)
}

fn paths_limit(max_paths: u64) -> ProbabilityDocumentError {
    ProbabilityDocumentError::Build(Box::new(crate::ExactProbBuildIssue::Limit {
        limit: crate::ModelCheckLimit::ExactProbMaxWitnessPaths,
        value: max_paths,
    }))
}

/// A frontier node of the most-probable-first path search.
struct Frontier {
    probability: Rational,
    order: usize,
    at: Key,
    trail: Vec<Edge>,
}

impl PartialEq for Frontier {
    fn eq(&self, other: &Self) -> bool {
        self.cmp(other) == Ordering::Equal
    }
}
impl Eq for Frontier {}
impl PartialOrd for Frontier {
    fn partial_cmp(&self, other: &Self) -> Option<Ordering> {
        Some(self.cmp(other))
    }
}
impl Ord for Frontier {
    fn cmp(&self, other: &Self) -> Ordering {
        self.probability
            .cmp(&other.probability)
            .then(other.order.cmp(&self.order))
    }
}

fn evidence(
    system: &ModelSystem<'_>,
    root: &Root,
    bound: &Bound,
    item: &ObligationIdentity,
    max_paths: u64,
    arith: &mut Arith<'_>,
) -> Result<ProbabilisticCounterexample, ProbabilityDocumentError> {
    let reachable = activatable(&root.walk, arith.cancel)?;
    let mut paths: Vec<Vec<Edge>> = Vec::new();
    let mut violating = rational(0);
    let mut not_activated = rational(0);
    let mut order = 0_usize;
    let mut frontier = BinaryHeap::from([Frontier {
        probability: rational(1),
        order,
        at: root.walk.root.clone(),
        trail: Vec::new(),
    }]);
    // Most probable first; the graph is acyclic, so every trail ends.
    while let Some(node) = frontier.pop() {
        poll(arith.cancel)?;
        let state = root
            .walk
            .states
            .get(&node.at)
            .ok_or(ProbabilityDocumentError::Malformed)?;
        match leaf_of(bound, state, reachable.contains(&node.at)) {
            Some(Leaf::Other) => continue,
            Some(leaf) => {
                if u64::try_from(paths.len()).unwrap_or(u64::MAX) >= max_paths {
                    return Err(paths_limit(max_paths));
                }
                let mass = if leaf == Leaf::Violating {
                    &mut violating
                } else {
                    &mut not_activated
                };
                *mass = arith.apply(filament_exact::RationalArithmetic::Add(
                    mass,
                    &node.probability,
                ))?;
                paths.push(node.trail);
                if refutes(bound, &violating, &not_activated, arith)? {
                    break;
                }
            }
            None => {
                for edge in &state.edges {
                    order += 1;
                    let chance = arith.apply(filament_exact::RationalArithmetic::Multiply(
                        &node.probability,
                        &edge.probability,
                    ))?;
                    let mut trail = node.trail.clone();
                    trail.push(edge.clone());
                    frontier.push(Frontier {
                        probability: chance,
                        order,
                        at: edge.to.clone(),
                        trail,
                    });
                }
            }
        }
    }
    if !refutes(bound, &violating, &not_activated, arith)? {
        return Err(ProbabilityDocumentError::Malformed);
    }
    let paths = paths
        .iter()
        .map(|trail| path_of(system, root, trail))
        .collect::<Result<Vec<_>, _>>()?;
    Ok(ProbabilisticCounterexample {
        item: item.clone(),
        binding: root.over.as_ref().map(|(_, reference)| reference.clone()),
        instance: Some(root.reference.clone()),
        initial: root.start.clone(),
        initial_key: root.walk.root.clone(),
        scheduler: Vec::new(),
        paths,
        subsystem: None,
    })
}

fn path_of(
    system: &ModelSystem<'_>,
    root: &Root,
    trail: &[Edge],
) -> Result<ProbabilityWitnessPath, ProbabilityDocumentError> {
    let steps = trail
        .iter()
        .map(|edge| {
            let post = root
                .walk
                .models
                .get(&edge.to)
                .ok_or(ProbabilityDocumentError::Malformed)?;
            let schedule = crate::Schedule::of(system, &edge.action)
                .map_err(|_| ProbabilityDocumentError::Malformed)?;
            Ok(ProbabilityWitnessStep {
                choice: crate::ProductAction::Identity(schedule),
                action: Some(edge.action.clone()),
                transition: Some(edge.transition.clone()),
                draw: Some(edge.draw.clone()),
                post: post.clone(),
                post_key: edge.to.clone(),
                resolved: None,
                elapsed: rational(0),
            })
        })
        .collect::<Result<Vec<_>, ProbabilityDocumentError>>()?;
    Ok(ProbabilityWitnessPath { steps })
}

/// Reproduce a path-set refutation of one instance: rebuild the instance's
/// phase graph from the checked subject, walk every path through that graph,
/// compare each step's identity, transition, draw and post-state, classify its
/// end as violating or not activated, recompute `V` and `N` and apply FSpec
/// FR-413's bound. Nothing in `evidence` is trusted beyond naming the instance
/// and the paths.
///
/// # Errors
/// An unsupported subject, a refused expansion or predicate, the configured
/// limits or the supplied cancellation.
pub fn replay_on_each_witness(
    system: &ModelSystem<'_>,
    claims: &[CheckedProbabilisticClaim],
    item: &ObligationIdentity,
    evidence: &ProbabilisticCounterexample,
    limits: ProbabilityDocumentLimits,
    max_paths: u64,
    cancel: &Cancel,
) -> Result<ProbabilityWitnessReplay, ProbabilityDocumentError> {
    replay_on_each_witness_with_work_scope(
        system, claims, item, evidence, limits, max_paths, cancel, None,
    )
}

/// [`replay_on_each_witness`] using the item's shared work allowance.
#[implements("FR-203-AC-32", "FR-875-AC-9", "FR-875-AC-10")]
#[allow(clippy::too_many_arguments)]
pub fn replay_on_each_witness_with_work_scope(
    system: &ModelSystem<'_>,
    claims: &[CheckedProbabilisticClaim],
    item: &ObligationIdentity,
    evidence: &ProbabilisticCounterexample,
    limits: ProbabilityDocumentLimits,
    max_paths: u64,
    cancel: &Cancel,
    work: Option<&filament_exact::WorkScope>,
) -> Result<ProbabilityWitnessReplay, ProbabilityDocumentError> {
    let claim = bind_claim(claims, item, cancel)?;
    if matches!(claim.activation, ClaimActivation::Each { .. })
        && super::timed::is_window_claim(&claim)
        && evidence.instance.is_some()
        && evidence.subsystem.is_some()
    {
        return replay_on_each_window_subsystem(
            system, claims, &claim, item, evidence, limits, cancel, work,
        );
    }
    let subject = subject(system, claims, item, cancel)?;
    if &evidence.item != item || evidence.subsystem.is_some() {
        return Ok(ProbabilityWitnessReplay::Parity);
    }
    let Some(named) = &evidence.instance else {
        return Ok(ProbabilityWitnessReplay::Parity);
    };
    if u64::try_from(evidence.paths.len()).unwrap_or(u64::MAX) > max_paths {
        return Err(paths_limit(max_paths));
    }
    let found = match roots(system, &subject, limits, cancel)? {
        RootsOutcome::Complete(found) => found,
        RootsOutcome::Undefined(evidence) => {
            return Err(ProbabilityDocumentError::UndefinedPredicate(
                evidence.evaluation.cause,
            ))
        }
    };
    let Some(root) = found.iter().find(|root| {
        &root.reference == named
            && root.walk.root == evidence.initial_key
            && root.over.as_ref().map(|(_, reference)| reference) == evidence.binding.as_ref()
            && system
                .state_key(
                    &root.start,
                    filament_semantic_value::identity_limits::IdentityLimits::default(),
                )
                .ok()
                .map(|(model, _)| model)
                == system
                    .state_key(
                        &evidence.initial,
                        filament_semantic_value::identity_limits::IdentityLimits::default(),
                    )
                    .ok()
                    .map(|(model, _)| model)
    }) else {
        return Ok(ProbabilityWitnessReplay::Parity);
    };
    let mut meter = limits.accounting_meter_in_scope(cancel, work);
    let mut arith = Arith {
        meter: &mut meter,
        cancel,
        limits,
    };
    let rebuilt = rebuilt::build(system, &subject, limits, cancel)?;
    let mut violating = rational(0);
    let mut not_activated = rational(0);
    let mut trails: BTreeSet<Vec<(Key, usize)>> = BTreeSet::new();
    for path in &evidence.paths {
        poll(cancel)?;
        let mut at = &root.walk.root;
        let mut probability = rational(1);
        let mut trail = Vec::new();
        for step in &path.steps {
            let Some(state) = root.walk.states.get(at) else {
                return Ok(ProbabilityWitnessReplay::Parity);
            };
            let Some((index, edge)) = state.edges.iter().enumerate().find(|(_, edge)| {
                edge.to == step.post_key
                    && step.action.as_ref() == Some(&edge.action)
                    && step.transition.as_ref() == Some(&edge.transition)
                    && step.draw.as_ref().is_some_and(|draw| {
                        fsl_eval::simulation::model::same_values(draw, &edge.draw)
                    })
                    && crate::Schedule::of(system, &edge.action).is_ok_and(|schedule| {
                        step.choice == crate::ProductAction::Identity(schedule)
                    })
                    && step.elapsed == rational(0)
            }) else {
                return Ok(ProbabilityWitnessReplay::Parity);
            };
            let named_state = system
                .state_key(
                    &step.post,
                    filament_semantic_value::identity_limits::IdentityLimits::default(),
                )
                .map(|(model, _)| model);
            let walked = root.walk.models.get(&edge.to).map(|model| {
                system
                    .state_key(
                        model,
                        filament_semantic_value::identity_limits::IdentityLimits::default(),
                    )
                    .map(|(model, _)| model)
            });
            if !matches!((named_state, walked), (Ok(left), Some(Ok(right))) if left == right) {
                return Ok(ProbabilityWitnessReplay::Parity);
            }
            probability = arith.apply(filament_exact::RationalArithmetic::Multiply(
                &probability,
                &edge.probability,
            ))?;
            trail.push((edge.to.clone(), index));
            at = &edge.to;
        }
        // A not-activated path ends where the checker's own search, over the
        // graph it rebuilds, finds no activating state reachable.
        let activates = rebuilt::reaches_activation(&rebuilt, at, cancel)?;
        let leaf = root
            .walk
            .states
            .get(at)
            .and_then(|state| leaf_of(subject.bound, state, activates));
        let mass = match leaf {
            Some(Leaf::Violating) => &mut violating,
            Some(Leaf::NotActivated) => &mut not_activated,
            Some(Leaf::Other) | None => return Ok(ProbabilityWitnessReplay::Parity),
        };
        *mass = arith.apply(filament_exact::RationalArithmetic::Add(mass, &probability))?;
        if !trails.insert(trail) {
            return Ok(ProbabilityWitnessReplay::Parity);
        }
    }
    // Sorted trails put every extension of a trail right after it, so a
    // trail that prefixes another is adjacent to one.
    let ordered: Vec<&Vec<(Key, usize)>> = trails.iter().collect();
    if ordered.windows(2).any(|pair| pair[1].starts_with(pair[0])) {
        return Ok(ProbabilityWitnessReplay::Parity);
    }
    if !refutes(subject.bound, &violating, &not_activated, &mut arith)? {
        return Ok(ProbabilityWitnessReplay::Parity);
    }
    Ok(ProbabilityWitnessReplay::Reproduced(Box::new(
        ReproducedProbabilityWitness::reproduced(evidence.clone(), violating),
    )))
}

/// Independently replay an undefined guard or target path for one `on each`
/// instance. The checker re-executes every supplied transition and reads the
/// named predicate at the path's final state; it does not accept the
/// producer's product graph.
#[allow(clippy::too_many_arguments)]
#[implements("FR-203-AC-33", "FR-875-AC-9", "FR-875-AC-10")]
pub(in crate::probability_certificate) fn replay_on_each_undefined_witness_with_work_scope(
    system: &ModelSystem<'_>,
    claims: &[CheckedProbabilisticClaim],
    item: &ObligationIdentity,
    witness: &ProbabilityUndefinedWitness,
    limits: ProbabilityDocumentLimits,
    max_paths: u64,
    cancel: &Cancel,
    work: Option<&filament_exact::WorkScope>,
) -> Result<ProbabilityWitnessReplay, ProbabilityDocumentError> {
    let subject = subject(system, claims, item, cancel)?;
    let evidence = &witness.path;
    let Some(named) = evidence.instance.as_ref() else {
        return Ok(ProbabilityWitnessReplay::Parity);
    };
    let [path] = evidence.paths.as_slice() else {
        return Ok(ProbabilityWitnessReplay::Parity);
    };
    if evidence.item != *item
        || evidence.subsystem.is_some()
        || u64::try_from(evidence.paths.len()).unwrap_or(u64::MAX) > max_paths
    {
        return Ok(ProbabilityWitnessReplay::Parity);
    }
    let instances = Instances::of(system, subject.claim)?;
    if !instances
        .each
        .iter()
        .any(|(_, reference)| reference == named)
    {
        return Ok(ProbabilityWitnessReplay::Parity);
    }
    let over = match (&subject.claim.over, &evidence.binding) {
        (None, None) => None,
        (Some(_), Some(binding)) => {
            let found = instances
                .overs
                .iter()
                .flatten()
                .find(|(_, reference)| reference == binding)
                .map(|(_, reference)| reference);
            let Some(found) = found else {
                return Ok(ProbabilityWitnessReplay::Parity);
            };
            Some(found)
        }
        _ => return Ok(ProbabilityWitnessReplay::Parity),
    };
    let initial = system.initial();
    let Some(start) = initial.iter().find(|state| {
        system
            .state_key(
                state,
                filament_semantic_value::identity_limits::IdentityLimits::default(),
            )
            .ok()
            .map(|(_, key)| key)
            == system
                .state_key(
                    &evidence.initial,
                    filament_semantic_value::identity_limits::IdentityLimits::default(),
                )
                .ok()
                .map(|(_, key)| key)
    }) else {
        return Ok(ProbabilityWitnessReplay::Parity);
    };
    if start.anchor() != evidence.initial.anchor()
        || start.reached_by() != evidence.initial.reached_by()
    {
        return Ok(ProbabilityWitnessReplay::Parity);
    }
    let mut meter = limits.accounting_meter_in_scope(cancel, work);
    let mut spent = Spent::default();
    spent.state(&evidence.initial_key, limits)?;
    meter
        .charge(filament_exact::Charge::new(
            filament_exact::ChargePoint::GraphExpand,
        ))
        .map_err(|error| ProbabilityDocumentError::Accounting(Box::new(error)))?;
    let mut state = start.clone();
    let mut active = false;
    let instance = named;
    let binding = (over, instance);
    for position in 0..=path.steps.len() {
        poll(cancel)?;
        if !active {
            if let Some(guard) = &subject.guard {
                match holds(system, &state, guard, binding.0, binding.1, cancel) {
                    Ok(true) => active = true,
                    Ok(false) => {}
                    Err(ProbabilityDocumentError::UndefinedPredicate(cause)) => {
                        return replay_undefined_read(
                            system,
                            evidence,
                            witness,
                            &state,
                            binding,
                            false,
                            position,
                            crate::UndefinedLocus::Activation,
                            cause,
                            limits,
                            cancel,
                        )
                    }
                    Err(error) => return Err(error),
                }
            } else {
                active = true;
            }
        }
        let current_key = phase_key(
            system,
            binding.0,
            binding.1,
            &state,
            phase_of(active),
            limits,
            cancel,
        )?;
        if position == 0 && current_key != evidence.initial_key {
            return Ok(ProbabilityWitnessReplay::Parity);
        }
        if active {
            match holds(system, &state, subject.target, binding.0, binding.1, cancel) {
                Ok(true) => return Ok(ProbabilityWitnessReplay::Parity),
                Ok(false) => {}
                Err(ProbabilityDocumentError::UndefinedPredicate(cause)) => {
                    return replay_undefined_read(
                        system,
                        evidence,
                        witness,
                        &state,
                        binding,
                        true,
                        position,
                        crate::UndefinedLocus::ClaimPredicate(crate::ClaimPredicate::Target),
                        cause,
                        limits,
                        cancel,
                    )
                }
                Err(error) => return Err(error),
            }
        }
        if position == path.steps.len() {
            break;
        }
        let step = &path.steps[position];
        spent.edge(limits)?;
        spent.state(&step.post_key, limits)?;
        meter
            .charge(filament_exact::Charge::new(
                filament_exact::ChargePoint::GraphEdge,
            ))
            .map_err(|error| ProbabilityDocumentError::Accounting(Box::new(error)))?;
        meter
            .charge(filament_exact::Charge::new(
                filament_exact::ChargePoint::GraphExpand,
            ))
            .map_err(|error| ProbabilityDocumentError::Accounting(Box::new(error)))?;
        let schedule = crate::Schedule::of(
            system,
            step.action
                .as_ref()
                .ok_or(ProbabilityDocumentError::Malformed)?,
        )
        .map_err(|_| ProbabilityDocumentError::Malformed)?;
        if step.choice != crate::ProductAction::Identity(schedule) {
            return Ok(ProbabilityWitnessReplay::Parity);
        }
        let available = moves(system, &state, subject.workload, cancel)?;
        let found = available.iter().find(|candidate| {
            let Some(draw) = step.draw.as_ref() else {
                return false;
            };
            candidate.probability != rational(0)
                && candidate.identity.as_ref() == step.action.as_ref()
                && matches!((&candidate.transition, &step.transition),
                    (TransitionId::Operation(left), Some(right)) if left == right)
                && fsl_eval::simulation::model::same_values(&candidate.random, draw)
                && system
                    .state_key(
                        &candidate.post,
                        filament_semantic_value::identity_limits::IdentityLimits::default(),
                    )
                    .ok()
                    == system
                        .state_key(
                            &step.post,
                            filament_semantic_value::identity_limits::IdentityLimits::default(),
                        )
                        .ok()
        });
        let Some(found) = found else {
            return Ok(ProbabilityWitnessReplay::Parity);
        };
        let next_active = if active {
            true
        } else {
            match &subject.guard {
                Some(guard) => {
                    match holds(system, &found.post, guard, binding.0, binding.1, cancel) {
                        Ok(active) => active,
                        Err(ProbabilityDocumentError::UndefinedPredicate(_)) => false,
                        Err(error) => return Err(error),
                    }
                }
                None => true,
            }
        };
        let expected_key = phase_key(
            system,
            binding.0,
            binding.1,
            &found.post,
            phase_of(next_active),
            limits,
            cancel,
        )?;
        if expected_key != step.post_key {
            return Ok(ProbabilityWitnessReplay::Parity);
        }
        state = found.post.clone();
        active = next_active;
    }
    Ok(ProbabilityWitnessReplay::Parity)
}

#[allow(clippy::too_many_arguments)]
#[implements("FR-875-AC-9", "FR-875-AC-10")]
fn replay_undefined_read(
    system: &ModelSystem<'_>,
    evidence: &ProbabilisticCounterexample,
    witness: &ProbabilityUndefinedWitness,
    state: &ModelSimState,
    binding: (Option<&ObjectReference>, &ObjectReference),
    active: bool,
    position: usize,
    locus: crate::UndefinedLocus,
    cause: fsl_eval::temporal::UndefinedCause,
    limits: ProbabilityDocumentLimits,
    cancel: &Cancel,
) -> Result<ProbabilityWitnessReplay, ProbabilityDocumentError> {
    if position != evidence.paths.first().map_or(0, |path| path.steps.len()) {
        return Ok(ProbabilityWitnessReplay::Parity);
    }
    let state_key = system
        .state_key(
            state,
            filament_semantic_value::identity_limits::IdentityLimits::default(),
        )
        .map_err(|_| ProbabilityDocumentError::Malformed)?
        .1;
    let product_state = phase_key(
        system,
        binding.0,
        binding.1,
        state,
        phase_of(active),
        limits,
        cancel,
    )?;
    let expected = crate::UndefinedEvaluation {
        site: crate::UndefinedSite {
            position: u64::try_from(position).unwrap_or(u64::MAX),
            state_key,
            locus,
            transition: None,
            time: None,
        },
        cause,
    };
    if expected != witness.evaluation
        || product_state != witness.product_state
        || (position == 0 && product_state != evidence.initial_key)
    {
        return Ok(ProbabilityWitnessReplay::Parity);
    }
    Ok(ProbabilityWitnessReplay::Reproduced(Box::new(
        ReproducedProbabilityWitness::reproduced_undefined(evidence.clone(), witness.clone()),
    )))
}

pub(super) fn admit_on_each_window_subsystem(
    bytes: &[u8],
    limits: ProbabilityDocumentLimits,
    cancel: &Cancel,
) -> Result<(), ProbabilityDocumentError> {
    let mut meter = limits.accounting_meter(cancel);
    decode_timed_windows(bytes, limits, cancel, &mut meter).map(|_| ())
}

#[allow(
    clippy::too_many_arguments,
    reason = "each parameter is a distinct input of this one call; a bundling struct would only rename them"
)]
#[implements("FR-204-AC-57")]
fn replay_on_each_window_subsystem(
    system: &ModelSystem<'_>,
    claims: &[CheckedProbabilisticClaim],
    claim: &CheckedProbabilisticClaim,
    item: &ObligationIdentity,
    evidence: &ProbabilisticCounterexample,
    limits: ProbabilityDocumentLimits,
    cancel: &Cancel,
    work: Option<&filament_exact::WorkScope>,
) -> Result<ProbabilityWitnessReplay, ProbabilityDocumentError> {
    use crate::probability_certificate::ProbabilityWitnessReplay as Replay;

    if &evidence.item != item || !evidence.paths.is_empty() || !evidence.scheduler.is_empty() {
        return Ok(Replay::Parity);
    }
    let Some(named_instance) = &evidence.instance else {
        return Ok(Replay::Parity);
    };
    let Some(subsystem) = &evidence.subsystem else {
        return Ok(Replay::Parity);
    };
    let mut meter = limits.accounting_meter_in_scope(cancel, work);
    let (identity, roots) = decode_timed_windows(subsystem.as_bytes(), limits, cancel, &mut meter)?;
    if &identity != item {
        return Ok(Replay::Parity);
    }
    let instance_text = fsl_eval::simulation::model::reference_canonical_text(named_instance)
        .map_err(|_| ProbabilityDocumentError::Malformed)?;
    let over_text = evidence
        .binding
        .as_ref()
        .map(fsl_eval::simulation::model::reference_canonical_text)
        .transpose()
        .map_err(|_| ProbabilityDocumentError::Malformed)?;
    let Some(root) = roots.iter().find(|root| {
        root.initial == evidence.initial_key
            && root.instance == instance_text
            && root.over == over_text
    }) else {
        return Ok(Replay::Parity);
    };
    if roots
        .iter()
        .filter(|candidate| {
            candidate.initial == evidence.initial_key
                && candidate.instance == instance_text
                && candidate.over == over_text
        })
        .count()
        != 1
    {
        return Ok(Replay::Parity);
    }
    let timed = fsl_eval::simulation::model::TimedSystem::new(system, &claim.subject.alias)
        .map_err(|_| ProbabilityDocumentError::Unsupported)?;
    let initials = timed.initial();
    let Some(initial) = initials.get(root.initial_index as usize) else {
        return Ok(Replay::Parity);
    };
    let named_initial = system
        .state_key(
            &evidence.initial,
            filament_semantic_value::identity_limits::IdentityLimits::default(),
        )
        .map(|(model, _)| model);
    let expected_initial = system
        .state_key(
            initial.discrete(),
            filament_semantic_value::identity_limits::IdentityLimits::default(),
        )
        .map(|(model, _)| model);
    if !matches!((named_initial, expected_initial), (Ok(named), Ok(expected)) if named == expected)
    {
        return Ok(Replay::Parity);
    }
    let checked = check_timed_windows_mode(
        system,
        claims,
        item,
        subsystem.as_bytes(),
        limits,
        cancel,
        work,
        false,
    )?;
    let ExactProbabilityCertificateCheck::Accepted(accepted) = checked else {
        return Ok(Replay::Parity);
    };
    let (Some(values), Some(bindings), Some(instances)) = (
        accepted.initial_values(),
        accepted.initial_bindings(),
        accepted.initial_instances(),
    ) else {
        return Err(ProbabilityDocumentError::Malformed);
    };
    let row = values.iter().zip(bindings).zip(instances).find_map(
        |(((initial_index, value), binding), instance)| {
            (*initial_index == root.initial_index
                && *binding == evidence.binding
                && *instance == Some(named_instance.clone()))
            .then_some(value.as_ref())
            .flatten()
        },
    );
    let Some(value) = row else {
        return Ok(Replay::Parity);
    };
    let bound = match &claim.form {
        ProbForm::Probability { bound, .. } | ProbForm::MeanOfFraction { bound, .. } => bound,
        _ => return Err(ProbabilityDocumentError::Unsupported),
    };
    let violates = match bound {
        Bound::AtLeast(threshold) => value < &threshold,
        Bound::AtMost(threshold) => value > &threshold,
    };
    if !violates {
        return Ok(Replay::Parity);
    }
    Ok(Replay::Reproduced(Box::new(
        ReproducedProbabilityWitness::reproduced(evidence.clone(), rational(1)),
    )))
}

#[derive(Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
struct WireProfile {
    profile: String,
    optimization: String,
}
/// An `exact` part of the `ratio` certificate (FSpec FR-412).
#[derive(Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
struct WirePart {
    identity: WireIdentity,
    objective: WireProfile,
    kind: String,
    values: Vec<WireValue>,
    ranking: Vec<WireRank>,
}
#[derive(Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
struct WireConditional {
    mode: String,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    numerator: Option<WirePart>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    denominator: Option<WirePart>,
}
#[derive(Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
struct WireOnEach {
    identity: WireIdentity,
    objective: WireProfile,
    kind: String,
    /// Present, and empty, only in a `vacuous` document.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    values: Option<Vec<WireValue>>,
    conditional: Option<WireConditional>,
}

/// The rows of the `ratio` parts and their shared ranks.
struct Parts<'a> {
    numerator: &'a [ExactProbabilityValue],
    denominator: &'a [ExactProbabilityValue],
    ranking: &'a [(Key, u64)],
}

struct Events<'a> {
    identity: &'a ObligationIdentity,
    /// The `ratio` parts, or `None` for the `vacuous` mode.
    parts: Option<Parts<'a>>,
}

impl Events<'_> {
    fn head<S: quire_canonical::Sink + ?Sized>(
        &self,
        kind: &str,
        writer: &mut quire_canonical::Writer<'_, S>,
    ) -> Result<(), quire_canonical::Error> {
        writer.name("identity")?;
        writer.begin_object()?;
        writer.name("node_id")?;
        fsl_foundation::node_wire::encode_node_key(self.identity.node(), writer)?;
        writer.name("model")?;
        match self.identity.model() {
            Some(model) => writer.string(model.as_str())?,
            None => writer.null()?,
        }
        writer.name("ordinal")?;
        writer.integer(i128::from(self.identity.ordinal()))?;
        writer.end_object()?;
        writer.name("objective")?;
        writer.begin_object()?;
        writer.name("profile")?;
        writer.string(PROFILE)?;
        writer.name("optimization")?;
        writer.string("workload")?;
        writer.end_object()?;
        writer.name("kind")?;
        writer.string(kind)
    }

    fn part<S: quire_canonical::Sink + ?Sized>(
        &self,
        rows: &[ExactProbabilityValue],
        ranking: &[(Key, u64)],
        writer: &mut quire_canonical::Writer<'_, S>,
    ) -> Result<(), quire_canonical::Error> {
        writer.begin_object()?;
        self.head("exact", writer)?;
        writer.name("values")?;
        writer.begin_array()?;
        for row in rows {
            writer.begin_object()?;
            writer.name("state")?;
            writer.string(&URL_SAFE_NO_PAD.encode(row.state.as_bytes()))?;
            writer.name("value")?;
            writer.begin_object()?;
            writer.name("numerator")?;
            writer.string(&row.value.numerator().to_string())?;
            writer.name("denominator")?;
            writer.string(&row.value.denominator().to_string())?;
            writer.end_object()?;
            writer.end_object()?;
        }
        writer.end_array()?;
        writer.name("ranking")?;
        writer.begin_array()?;
        for (state, rank) in ranking {
            writer.begin_object()?;
            writer.name("rank")?;
            writer.integer(i128::from(*rank))?;
            writer.name("state")?;
            writer.string(&URL_SAFE_NO_PAD.encode(state.as_bytes()))?;
            writer.end_object()?;
        }
        writer.end_array()?;
        writer.end_object()
    }
}

impl quire_canonical::Encode for Events<'_> {
    fn encode_into<S: quire_canonical::Sink + ?Sized>(
        &self,
        writer: &mut quire_canonical::Writer<'_, S>,
    ) -> Result<(), quire_canonical::Error> {
        writer.begin_object()?;
        self.head("conditional", writer)?;
        if self.parts.is_none() {
            writer.name("values")?;
            writer.begin_array()?;
            writer.end_array()?;
        }
        writer.name("conditional")?;
        writer.begin_object()?;
        writer.name("mode")?;
        match &self.parts {
            Some(parts) => {
                writer.string("ratio")?;
                writer.name("numerator")?;
                self.part(parts.numerator, parts.ranking, writer)?;
                writer.name("denominator")?;
                self.part(parts.denominator, parts.ranking, writer)?;
            }
            None => writer.string("vacuous")?,
        }
        writer.end_object()?;
        writer.end_object()
    }
}

fn encode(
    identity: &ObligationIdentity,
    parts: Option<Parts<'_>>,
    limits: ProbabilityDocumentLimits,
    cancel: &Cancel,
) -> Result<Vec<u8>, ProbabilityDocumentError> {
    let admission = RefCell::new(writer::Admission::with_used(
        limits.storage_bytes,
        cancel,
        0,
    ));
    let events = Events { identity, parts };
    let result = writer::encode_reserved(&events, limits.bytes, &admission);
    if let Some(error) = admission.borrow_mut().take_stop() {
        return Err(error);
    }
    result
}

/// One decoded `exact` part: its value rows and rank rows, in the order
/// written.
struct PartRows {
    values: Vec<ExactProbabilityValue>,
    ranks: Vec<(Key, u64)>,
}

enum Mode {
    Ratio {
        numerator: PartRows,
        denominator: PartRows,
    },
    Vacuous,
}

struct Decoded {
    identity: ObligationIdentity,
    mode: Mode,
}

fn identity_of(wire: WireIdentity) -> Result<ObligationIdentity, ProbabilityDocumentError> {
    let node = fsl_foundation::node_wire::node_key_from_text(wire.node_id.get())
        .map_err(|_| ProbabilityDocumentError::Malformed)?;
    Ok(ObligationIdentity::new(
        node,
        wire.model.map(crate::ModelIdentity::new),
        wire.ordinal,
    ))
}

struct DecodedWindowRoot {
    initial_index: u32,
    initial: Key,
    over: Option<String>,
    instance: String,
    activations: BTreeMap<Key, (ProbabilityProductKey, Vec<u8>)>,
    reset: DecodedWindowReset,
}

type WindowRootIdentity = (u32, Option<String>, String);

#[implements("FR-204-AC-57")]
fn map_window_roots(
    roots: Vec<DecodedWindowRoot>,
) -> Result<BTreeMap<WindowRootIdentity, DecodedWindowRoot>, ()> {
    let mut by_identity = BTreeMap::new();
    for root in roots {
        let key = (root.initial_index, root.over.clone(), root.instance.clone());
        if by_identity.insert(key, root).is_some() {
            return Err(());
        }
    }
    Ok(by_identity)
}

struct DecodedWindowReset {
    value: Option<Rational>,
    values: Vec<ExactProbabilityValue>,
    policy: BTreeMap<Key, (u32, Vec<u8>)>,
    ranking: BTreeMap<Key, u64>,
}

pub(super) fn timed_window_identity(
    bytes: &[u8],
    limits: ProbabilityDocumentLimits,
    cancel: &Cancel,
) -> Result<ObligationIdentity, ProbabilityDocumentError> {
    let mut meter = limits.accounting_meter(cancel);
    decode_timed_windows(bytes, limits, cancel, &mut meter).map(|(identity, _)| identity)
}

fn decode_timed_windows(
    bytes: &[u8],
    limits: ProbabilityDocumentLimits,
    cancel: &Cancel,
    meter: &mut filament_exact::Meter,
) -> Result<(ObligationIdentity, Vec<DecodedWindowRoot>), ProbabilityDocumentError> {
    poll(cancel)?;
    if u64::try_from(bytes.len()).unwrap_or(u64::MAX) > limits.bytes {
        return Err(exceeded(
            ProbabilityDocumentLimit::Bytes,
            limits.bytes,
            u64::try_from(bytes.len()).unwrap_or(u64::MAX),
        ));
    }
    let wire: WireOnEachWindow =
        serde_json::from_slice(bytes).map_err(|_| ProbabilityDocumentError::Malformed)?;
    if canonical(&wire, limits.bytes)? != bytes {
        return Err(ProbabilityDocumentError::Noncanonical);
    }
    if wire.objective.profile != WINDOW_PROFILE
        || wire.objective.optimization != "workload"
        || wire.kind != "timed-windows"
    {
        return Err(ProbabilityDocumentError::Unsupported);
    }
    let identity = identity_of(wire.identity)?;
    let mut roots = Vec::with_capacity(wire.roots.len());
    for root in wire.roots {
        poll(cancel)?;
        let initial = decode_key_with(&root.initial, limits, true)?;
        let mut activations = BTreeMap::new();
        let mut previous: Option<Key> = None;
        for activation in root.activations {
            poll(cancel)?;
            let key = decode_key_with(&activation.key, limits, true)?;
            let window_initial = decode_key_with(&activation.window_initial, limits, true)?;
            if previous.as_ref().is_some_and(|known| known >= &key) {
                return Err(ProbabilityDocumentError::MalformedMember("activations"));
            }
            previous = Some(key.clone());
            let document = URL_SAFE_NO_PAD
                .decode(activation.document)
                .map_err(|_| ProbabilityDocumentError::MalformedMember("document"))?;
            if u64::try_from(document.len()).unwrap_or(u64::MAX) > limits.bytes {
                return Err(exceeded(
                    ProbabilityDocumentLimit::Bytes,
                    limits.bytes,
                    u64::try_from(document.len()).unwrap_or(u64::MAX),
                ));
            }
            activations.insert(key, (window_initial, document));
        }
        let mut reset_values = Vec::with_capacity(root.reset.values.len());
        for row in root.reset.values {
            poll(cancel)?;
            reset_values.push(ExactProbabilityValue {
                state: decode_key_with(&row.state, limits, true)?,
                value: ratio(row.value, limits.scalar_bits, meter, cancel)?,
            });
        }
        ordered(reset_values.iter().map(|row| row.state.clone()))
            .map_err(|_| ProbabilityDocumentError::MalformedMember("reset.values"))?;
        let value = root
            .reset
            .value
            .map(|value| ratio(value, limits.scalar_bits, meter, cancel))
            .transpose()?;
        let mut policy = BTreeMap::new();
        let mut previous_policy: Option<Key> = None;
        for row in root.reset.policy {
            poll(cancel)?;
            let state = decode_key_with(&row.state, limits, true)?;
            if previous_policy
                .as_ref()
                .is_some_and(|known| known >= &state)
            {
                return Err(ProbabilityDocumentError::MalformedMember("reset.policy"));
            }
            previous_policy = Some(state.clone());
            let action = URL_SAFE_NO_PAD
                .decode(row.action)
                .map_err(|_| ProbabilityDocumentError::MalformedMember("reset.policy"))?;
            if policy.insert(state, (row.choice, action)).is_some() {
                return Err(ProbabilityDocumentError::MalformedMember("reset.policy"));
            }
        }
        let mut ranking = BTreeMap::new();
        let mut previous_rank: Option<Key> = None;
        for row in root.reset.ranking {
            poll(cancel)?;
            let state = decode_key_with(&row.state, limits, true)?;
            if row.rank == 0 || previous_rank.as_ref().is_some_and(|known| known >= &state) {
                return Err(ProbabilityDocumentError::MalformedMember("reset.ranking"));
            }
            previous_rank = Some(state.clone());
            if ranking.insert(state, row.rank).is_some() {
                return Err(ProbabilityDocumentError::MalformedMember("reset.ranking"));
            }
        }
        roots.push(DecodedWindowRoot {
            initial_index: root.initial_index,
            initial,
            over: root.over,
            instance: root.instance,
            activations,
            reset: DecodedWindowReset {
                value,
                values: reset_values,
                policy,
                ranking,
            },
        });
    }
    if roots.windows(2).any(|pair| {
        (
            pair[0].initial_index,
            &pair[0].initial,
            &pair[0].over,
            &pair[0].instance,
        ) >= (
            pair[1].initial_index,
            &pair[1].initial,
            &pair[1].over,
            &pair[1].instance,
        )
    }) {
        return Err(ProbabilityDocumentError::MalformedMember("roots"));
    }
    Ok((identity, roots))
}

#[ix_trace_rs::string_edge]
fn decode(
    bytes: &[u8],
    limits: ProbabilityDocumentLimits,
    cancel: &Cancel,
    meter: &mut filament_exact::Meter,
) -> Result<Decoded, ProbabilityDocumentError> {
    poll(cancel)?;
    if u64::try_from(bytes.len()).unwrap_or(u64::MAX) > limits.bytes {
        return Err(exceeded(
            ProbabilityDocumentLimit::Bytes,
            limits.bytes,
            u64::try_from(bytes.len()).unwrap_or(u64::MAX),
        ));
    }
    let wire: WireOnEach =
        serde_json::from_slice(bytes).map_err(|_| ProbabilityDocumentError::Malformed)?;
    if canonical(&wire, limits.bytes)? != bytes {
        return Err(ProbabilityDocumentError::Noncanonical);
    }
    if wire.objective.profile != PROFILE {
        return Err(ProbabilityDocumentError::Unsupported);
    }
    if wire.kind != "conditional" {
        return Err(ProbabilityDocumentError::MalformedMember("kind"));
    }
    let Some(conditional) = wire.conditional else {
        return Err(ProbabilityDocumentError::MalformedMember("conditional"));
    };
    let workload = wire.objective.optimization == "workload";
    // A `ratio` document has no top-level `values`; a `vacuous` one has them
    // empty (FR-201).
    let values_fit = match conditional.mode.as_str() {
        "ratio" => wire.values.is_none(),
        "vacuous" => wire.values.as_ref().is_some_and(Vec::is_empty),
        _ => true,
    };
    if !values_fit {
        return Err(ProbabilityDocumentError::MalformedMember("values"));
    }
    let identity = identity_of(wire.identity)?;
    let mode = match conditional.mode.as_str() {
        "ratio" if workload => {
            let mut part = |name: &'static str, part: Option<WirePart>| {
                let part = part.ok_or(ProbabilityDocumentError::MalformedMember(name))?;
                if part.kind != "exact"
                    || part.objective.profile != PROFILE
                    || part.objective.optimization != "workload"
                    || identity_of(part.identity)? != identity
                {
                    return Err(ProbabilityDocumentError::MalformedMember(name));
                }
                let mut values = Vec::with_capacity(part.values.len());
                for row in part.values {
                    poll(cancel)?;
                    values.push(ExactProbabilityValue {
                        state: decode_key_with(&row.state, limits, true)?,
                        value: ratio(row.value, limits.scalar_bits, meter, cancel)?,
                    });
                }
                ordered(values.iter().map(|row| row.state.clone()))
                    .map_err(|_| ProbabilityDocumentError::MalformedMember(name))?;
                let mut ranks = Vec::with_capacity(part.ranking.len());
                for row in part.ranking {
                    poll(cancel)?;
                    if row.rank > MAX_COUNT {
                        return Err(ProbabilityDocumentError::MalformedMember(name));
                    }
                    ranks.push((decode_key_with(&row.state, limits, true)?, row.rank));
                }
                ordered(ranks.iter().map(|(state, _)| state.clone()))
                    .map_err(|_| ProbabilityDocumentError::MalformedMember(name))?;
                Ok::<_, ProbabilityDocumentError>(PartRows { values, ranks })
            };
            let numerator = part("numerator", conditional.numerator)?;
            let denominator = part("denominator", conditional.denominator)?;
            Mode::Ratio {
                numerator,
                denominator,
            }
        }
        "vacuous"
            if workload && conditional.numerator.is_none() && conditional.denominator.is_none() =>
        {
            Mode::Vacuous
        }
        _ => return Err(ProbabilityDocumentError::MalformedMember("mode")),
    };
    Ok(Decoded { identity, mode })
}

pub(super) fn identity(
    bytes: &[u8],
    limits: ProbabilityDocumentLimits,
    cancel: &Cancel,
) -> Result<ObligationIdentity, ProbabilityDocumentError> {
    let mut meter = limits.accounting_meter(cancel);
    Ok(decode(bytes, limits, cancel, &mut meter)?.identity)
}

/// The checker's own phase graph, rebuilt from the checked subject. Its
/// construction, cycle test and activation search share no traversal or
/// ordering code with the producer above. What is shared is the model's step
/// relation, the predicate reader, the key encoder and the row semantics
/// (`Arith::expected`, `conditioned` and `meets`), which state the
/// part equations, the ratio and the threshold test once. The witness replay
/// classifies a not-activated path with this graph's search and reads each
/// step's action, transition and draw from the producer's walk, which is
/// where the step relation is evaluated.
mod rebuilt {
    use super::*;

    pub(super) struct Node {
        pub(super) active: bool,
        pub(super) leaf: Option<bool>,
        pub(super) next: Vec<(Key, Rational)>,
    }

    pub(super) struct RootRef {
        pub(super) initial: u32,
        pub(super) key: Key,
        pub(super) binding: Option<ObjectReference>,
        pub(super) instance: Option<ObjectReference>,
    }

    pub(super) struct Graph {
        pub(super) nodes: BTreeMap<Key, Node>,
        pub(super) roots: Vec<RootRef>,
    }

    pub(super) fn build(
        system: &ModelSystem<'_>,
        subject: &Subject<'_>,
        limits: ProbabilityDocumentLimits,
        cancel: &Cancel,
    ) -> Result<Graph, ProbabilityDocumentError> {
        let claim = subject.claim;
        let overs: Vec<Option<(ModelInstance, ObjectReference)>> = match &claim.over {
            None => vec![None],
            Some(over) => instances_of(system, &over.value_type)?
                .into_iter()
                .map(Some)
                .collect(),
        };
        let instances = instances_of(system, subject.instance_type)?;
        let mut spent = Spent::default();
        let mut graph = Graph {
            nodes: BTreeMap::new(),
            roots: Vec::new(),
        };
        for (position, start) in system.initial().into_iter().enumerate() {
            let initial =
                u32::try_from(position).map_err(|_| ProbabilityDocumentError::Malformed)?;
            for over in &overs {
                let over_ref = over.as_ref().map(|(_, reference)| reference);
                for (_, reference) in &instances {
                    let key = explore(
                        system,
                        subject,
                        &start,
                        over_ref,
                        reference,
                        limits,
                        &mut spent,
                        &mut graph.nodes,
                        cancel,
                    )?;
                    let (binding, bound_instance) = entry_binding(over.as_ref(), reference);
                    graph.roots.push(RootRef {
                        initial,
                        key,
                        binding,
                        instance: Some(bound_instance),
                    });
                }
            }
        }
        Ok(graph)
    }

    /// Depth-first from `start`, adding every reachable node; the root's key.
    #[allow(clippy::too_many_arguments)]
    fn explore(
        system: &ModelSystem<'_>,
        subject: &Subject<'_>,
        start: &ModelSimState,
        over: Option<&ObjectReference>,
        instance: &ObjectReference,
        limits: ProbabilityDocumentLimits,
        spent: &mut Spent,
        nodes: &mut BTreeMap<Key, Node>,
        cancel: &Cancel,
    ) -> Result<Key, ProbabilityDocumentError> {
        let guard_holds = |state: &ModelSimState| match &subject.guard {
            Some(guard) => holds(system, state, guard, over, instance, cancel),
            None => Ok(true),
        };
        let first = guard_holds(start)?;
        let root = phase_key(
            system,
            over,
            instance,
            start,
            phase_of(first),
            limits,
            cancel,
        )?;
        let mut visited: BTreeSet<Key> = BTreeSet::from([root.clone()]);
        spent.state(&root, limits)?;
        let mut stack = vec![(root.clone(), start.clone(), first)];
        while let Some((key, state, active)) = stack.pop() {
            poll(cancel)?;
            if nodes.contains_key(&key) {
                continue;
            }
            if active && holds(system, &state, subject.target, over, instance, cancel)? {
                nodes.insert(
                    key,
                    Node {
                        active,
                        leaf: Some(true),
                        next: Vec::new(),
                    },
                );
                continue;
            }
            let steps = moves(system, &state, subject.workload, cancel)?;
            let mut next = Vec::with_capacity(steps.len());
            for step in steps {
                poll(cancel)?;
                let next_active = active || guard_holds(&step.post)?;
                let to = phase_key(
                    system,
                    over,
                    instance,
                    &step.post,
                    phase_of(next_active),
                    limits,
                    cancel,
                )?;
                spent.edge(limits)?;
                if visited.insert(to.clone()) {
                    spent.state(&to, limits)?;
                    stack.push((to.clone(), step.post, next_active));
                }
                next.push((to, step.probability));
            }
            let leaf = next.is_empty().then_some(false);
            nodes.insert(key, Node { active, leaf, next });
        }
        Ok(root)
    }

    /// Whether the graph has a cycle, by repeatedly removing nodes with no
    /// remaining successor.
    pub(super) fn has_cycle(
        graph: &Graph,
        cancel: &Cancel,
    ) -> Result<bool, ProbabilityDocumentError> {
        let mut waiting: BTreeMap<&Key, usize> = graph
            .nodes
            .iter()
            .map(|(key, node)| (key, node.next.len()))
            .collect();
        let mut predecessors: BTreeMap<&Key, Vec<&Key>> = BTreeMap::new();
        for (key, node) in &graph.nodes {
            for (to, _) in &node.next {
                predecessors.entry(to).or_default().push(key);
            }
        }
        let mut ready: Vec<&Key> = waiting
            .iter()
            .filter(|(_, count)| **count == 0)
            .map(|(key, _)| *key)
            .collect();
        let mut removed = 0_usize;
        while let Some(key) = ready.pop() {
            poll(cancel)?;
            removed += 1;
            for before in predecessors.get(key).into_iter().flatten() {
                if let Some(count) = waiting.get_mut(before) {
                    *count -= 1;
                    if *count == 0 {
                        ready.push(before);
                    }
                }
            }
        }
        Ok(removed != graph.nodes.len())
    }

    /// Whether an active node is reachable from `root`.
    pub(super) fn reaches_activation(
        graph: &Graph,
        root: &Key,
        cancel: &Cancel,
    ) -> Result<bool, ProbabilityDocumentError> {
        let mut seen: BTreeSet<&Key> = BTreeSet::from([root]);
        let mut stack = vec![root];
        while let Some(key) = stack.pop() {
            poll(cancel)?;
            let node = graph
                .nodes
                .get(key)
                .ok_or(ProbabilityDocumentError::Malformed)?;
            if node.active {
                return Ok(true);
            }
            for (to, _) in &node.next {
                if seen.insert(to) {
                    stack.push(to);
                }
            }
        }
        Ok(false)
    }
}

fn reject(
    rule: ProbabilityCertificateRule,
    at: ProbabilityCertificateLocus,
) -> ExactProbabilityCertificateCheck {
    ExactProbabilityCertificateCheck::Rejected(ProbabilityCertificateRejection { rule, at })
}

fn part_name(part: Part) -> &'static str {
    match part {
        Part::Numerator => "numerator",
        Part::Denominator => "denominator",
    }
}

fn part_locus(key: &Key, part: Part) -> ProbabilityCertificateLocus {
    ProbabilityCertificateLocus::ProductPart {
        key: key.clone(),
        part: match part {
            Part::Numerator => ProbabilityCertificatePart::Numerator,
            Part::Denominator => ProbabilityCertificatePart::Denominator,
        },
    }
}

#[implements("FR-203-AC-30")]
pub(super) fn check(
    system: &ModelSystem<'_>,
    claims: &[CheckedProbabilisticClaim],
    item: &ObligationIdentity,
    bytes: &[u8],
    limits: ProbabilityDocumentLimits,
    cancel: &Cancel,
    work: Option<&filament_exact::WorkScope>,
) -> Result<ExactProbabilityCertificateCheck, ProbabilityDocumentError> {
    let mut meter = limits.accounting_meter_in_scope(cancel, work);
    let document = decode(bytes, limits, cancel, &mut meter)?;
    if &document.identity != item {
        return Err(ProbabilityDocumentError::IdentityMismatch);
    }
    // A `ratio` document offered for a claim under every scheduler or a free
    // delay is malformed at `mode`: the profile is a workload's (FR-201).
    if matches!(document.mode, Mode::Ratio { .. }) && free_scheduler(system, claims, item, cancel)?
    {
        return Ok(reject(
            ProbabilityCertificateRule::Malformed,
            ProbabilityCertificateLocus::Member("mode"),
        ));
    }
    let subject = subject(system, claims, item, cancel)?;
    let graph = rebuilt::build(system, &subject, limits, cancel)?;
    if graph.roots.is_empty() {
        return Err(ProbabilityDocumentError::Unsupported);
    }
    if rebuilt::has_cycle(&graph, cancel)? {
        return Err(ExactProbabilityGraphError::Cycle.into());
    }
    let side = match subject.bound {
        Bound::AtLeast(_) => ProbabilityBoundSide::AtLeast,
        Bound::AtMost(_) => ProbabilityBoundSide::AtMost,
    };
    // FR-201: the first initial complete product key in canonical order.
    let first = graph
        .roots
        .iter()
        .map(|root| &root.key)
        .min()
        .ok_or(ProbabilityDocumentError::Malformed)?;
    // The first initial complete product key, in canonical order, from which
    // the checker's own search reaches a first activating state.
    let mut activating: Option<&Key> = None;
    for root in &graph.roots {
        if rebuilt::reaches_activation(&graph, &root.key, cancel)?
            && activating.is_none_or(|known| root.key < *known)
        {
            activating = Some(&root.key);
        }
    }
    let (numerator, denominator) = match document.mode {
        Mode::Vacuous => {
            return Ok(match activating {
                Some(key) => reject(
                    ProbabilityCertificateRule::InequalityFails,
                    ProbabilityCertificateLocus::ProductState(key.clone()),
                ),
                None => ExactProbabilityCertificateCheck::AcceptedVacuous(
                    ProbabilityValueFreeAcceptance {
                        document: bytes.into(),
                        side,
                    },
                ),
            });
        }
        Mode::Ratio {
            numerator,
            denominator,
        } => (numerator, denominator),
    };
    let mut arith = Arith {
        meter: &mut meter,
        cancel,
        limits,
    };
    // Shape and coverage of both parts, before any arithmetic.
    let mut covered: Vec<(Part, Rows, BTreeMap<Key, u64>)> = Vec::with_capacity(2);
    for (part, rows) in [
        (Part::Numerator, numerator),
        (Part::Denominator, denominator),
    ] {
        let values: Rows = rows
            .values
            .iter()
            .map(|row| (row.state.clone(), row.value.clone()))
            .collect();
        let ranks: BTreeMap<Key, u64> = rows.ranks.iter().cloned().collect();
        if values.len() != graph.nodes.len()
            || ranks.len() != graph.nodes.len()
            || !graph
                .nodes
                .keys()
                .all(|key| values.contains_key(key) && ranks.contains_key(key))
        {
            return Ok(reject(
                ProbabilityCertificateRule::Malformed,
                ProbabilityCertificateLocus::Member(part_name(part)),
            ));
        }
        covered.push((part, values, ranks));
    }
    for (part, values, ranks) in &covered {
        let part = *part;
        for (key, node) in &graph.nodes {
            poll(cancel)?;
            let expected = arith.expected(
                node.active,
                node.leaf,
                node.next.iter().map(|(to, probability)| (to, probability)),
                part,
                &|target| {
                    values
                        .get(target)
                        .cloned()
                        .ok_or(ProbabilityDocumentError::Malformed)
                },
            )?;
            let Some(value) = values.get(key).filter(|value| **value == expected) else {
                return Ok(reject(
                    ProbabilityCertificateRule::InequalityFails,
                    part_locus(key, part),
                ));
            };
            // CE-3: a positive value that is not a target of the part has a
            // positive-valued successor of smaller rank.
            let target = node.active
                && match part {
                    Part::Denominator => true,
                    Part::Numerator => node.leaf == Some(true),
                };
            if *value > rational(0) && !target {
                let rank = ranks.get(key).ok_or(ProbabilityDocumentError::Malformed)?;
                let progress = node.next.iter().any(|(to, _)| {
                    values.get(to).is_some_and(|next| *next > rational(0))
                        && ranks.get(to).is_some_and(|next| next < rank)
                });
                if !progress {
                    return Ok(reject(
                        ProbabilityCertificateRule::RankBroken,
                        part_locus(key, part),
                    ));
                }
            }
        }
    }
    let (Some((_, denominator, _)), Some((_, numerator, _))) = (covered.pop(), covered.pop())
    else {
        return Err(ProbabilityDocumentError::Malformed);
    };
    // Vacuity: a numeric certificate where no initial key activates is
    // rejected; it is certified only through `vacuous`.
    if activating.is_none() {
        return Ok(reject(
            ProbabilityCertificateRule::InequalityFails,
            ProbabilityCertificateLocus::ProductState(first.clone()),
        ));
    }
    let mut coverage = Vec::with_capacity(graph.roots.len());
    let mut bindings = Vec::with_capacity(graph.roots.len());
    let mut instances = Vec::with_capacity(graph.roots.len());
    let mut missed: Option<Key> = None;
    let mut least: Option<Rational> = None;
    for root in &graph.roots {
        let value = conditioned(&root.key, &numerator, &denominator, &mut arith)?;
        match &value {
            // A zero denominator is vacuity only when the checker's own
            // search finds no activation reachable.
            None if rebuilt::reaches_activation(&graph, &root.key, cancel)? => {
                return Ok(reject(
                    ProbabilityCertificateRule::InequalityFails,
                    part_locus(&root.key, Part::Denominator),
                ));
            }
            None => {}
            Some(value) => {
                if !meets(subject.bound, value)
                    && missed.as_ref().is_none_or(|known| root.key < *known)
                {
                    missed = Some(root.key.clone());
                }
                let worse = match (&least, subject.bound) {
                    (None, _) => true,
                    (Some(known), Bound::AtLeast(_)) => value < known,
                    (Some(known), Bound::AtMost(_)) => value > known,
                };
                if worse {
                    least = Some(value.clone());
                }
            }
        }
        coverage.push((root.initial, value));
        bindings.push(root.binding.clone());
        instances.push(root.instance.clone());
    }
    if let Some(key) = missed {
        return Ok(reject(
            ProbabilityCertificateRule::ThresholdMissed,
            ProbabilityCertificateLocus::ProductState(key),
        ));
    }
    poll(cancel)?;
    let Some(least) = least else {
        return Err(ProbabilityDocumentError::Malformed);
    };
    Ok(ExactProbabilityCertificateCheck::Accepted(
        ExactProbabilityAcceptance {
            initial_values: Some(CheckedInitialValues {
                values: coverage,
                bindings,
                instances,
            }),
            bound: None,
            policy: Vec::new(),
            value: least,
            side,
            certificate: ExactProbabilityCertificate {
                values: rows_of(&numerator),
            },
            document: Some(bytes.into()),
        },
    ))
}

#[implements("FR-204-AC-57")]
#[allow(
    clippy::too_many_arguments,
    reason = "each parameter is a distinct input of this one call; a bundling struct would only rename them"
)]
pub(super) fn check_timed_windows(
    system: &ModelSystem<'_>,
    claims: &[CheckedProbabilisticClaim],
    item: &ObligationIdentity,
    bytes: &[u8],
    limits: ProbabilityDocumentLimits,
    cancel: &Cancel,
    work: Option<&filament_exact::WorkScope>,
) -> Result<ExactProbabilityCertificateCheck, ProbabilityDocumentError> {
    check_timed_windows_mode(system, claims, item, bytes, limits, cancel, work, true)
}

#[allow(
    clippy::too_many_arguments,
    reason = "each parameter is a distinct input of this one call; a bundling struct would only rename them"
)]
#[implements("FR-204-AC-57")]
fn check_timed_windows_mode(
    system: &ModelSystem<'_>,
    claims: &[CheckedProbabilisticClaim],
    item: &ObligationIdentity,
    bytes: &[u8],
    limits: ProbabilityDocumentLimits,
    cancel: &Cancel,
    work: Option<&filament_exact::WorkScope>,
    enforce_bound: bool,
) -> Result<ExactProbabilityCertificateCheck, ProbabilityDocumentError> {
    let mut meter = limits.accounting_meter_in_scope(cancel, work);
    let mut storage = 0_u64;
    let (identity, roots) = decode_timed_windows(bytes, limits, cancel, &mut meter)?;
    if &identity != item {
        return Err(ProbabilityDocumentError::IdentityMismatch);
    }
    if !crate::probability_certificate::claims_match_evaluator(system, claims) {
        return Err(ProbabilityDocumentError::IdentityMismatch);
    }
    let claim = bind_claim(claims, item, cancel)?;
    if !matches!(claim.activation, ClaimActivation::Each { .. })
        || !super::timed::is_window_claim(&claim)
        || !matches!(claim.scheduler, ProbScheduler::Workload(_))
        || !claim.fairness.is_empty()
    {
        return Err(ProbabilityDocumentError::Unsupported);
    }
    let bound = match &claim.form {
        ProbForm::Probability { bound, .. } | ProbForm::MeanOfFraction { bound, .. } => bound,
        _ => return Err(ProbabilityDocumentError::Unsupported),
    };
    let timed = fsl_eval::simulation::model::TimedSystem::new(system, &claim.subject.alias)
        .map_err(|_| ProbabilityDocumentError::Unsupported)?;
    let scale = super::timed::window_digital_scale(system, &timed, &claim, limits, cancel)?;
    let starts = timed.initial();
    let instances = Instances::of(system, &claim)?;
    if starts.len() != instances.initials.len() {
        return Err(ProbabilityDocumentError::Malformed);
    }
    let expected = starts
        .len()
        .checked_mul(instances.overs.len())
        .and_then(|count| count.checked_mul(instances.each.len()))
        .ok_or(ProbabilityDocumentError::Malformed)?;
    if roots.len() != expected {
        return Ok(reject(
            ProbabilityCertificateRule::Malformed,
            ProbabilityCertificateLocus::Member("roots"),
        ));
    }
    let mut by_identity = match map_window_roots(roots) {
        Ok(roots) => roots,
        Err(()) => {
            return Ok(reject(
                ProbabilityCertificateRule::Malformed,
                ProbabilityCertificateLocus::Member("roots"),
            ));
        }
    };
    let mut coverage = Vec::with_capacity(expected);
    let mut bindings = Vec::with_capacity(expected);
    let mut instance_values = Vec::with_capacity(expected);
    let mut least: Option<Rational> = None;
    let mut any_activated = false;
    for (initial_index, initial) in starts.into_iter().enumerate() {
        poll(cancel)?;
        let initial_index =
            u32::try_from(initial_index).map_err(|_| ProbabilityDocumentError::Malformed)?;
        for over in &instances.overs {
            for (_, reference) in &instances.each {
                poll(cancel)?;
                let over_reference = over.as_ref().map(|(_, reference)| reference);
                let over_text = over_reference
                    .map(fsl_eval::simulation::model::reference_canonical_text)
                    .transpose()
                    .map_err(|_| ProbabilityDocumentError::Malformed)?;
                let instance_text =
                    fsl_eval::simulation::model::reference_canonical_text(reference)
                        .map_err(|_| ProbabilityDocumentError::Malformed)?;
                let Some(root) =
                    by_identity.remove(&(initial_index, over_text.clone(), instance_text))
                else {
                    return Ok(reject(
                        ProbabilityCertificateRule::Malformed,
                        ProbabilityCertificateLocus::Member("roots"),
                    ));
                };
                let mut references = over_reference.cloned().into_iter().collect::<Vec<_>>();
                references.push(reference.clone());
                let (prefix_graph, activation_roots) = super::timed::activation_prefix(
                    system,
                    &timed,
                    &claim,
                    initial.clone(),
                    reference,
                    references,
                    scale,
                    limits,
                    cancel,
                    &mut meter,
                    &mut storage,
                )?;
                if prefix_graph.initial != root.initial
                    || activation_roots.len() != root.activations.len()
                {
                    return Ok(reject(
                        ProbabilityCertificateRule::Malformed,
                        ProbabilityCertificateLocus::Member("roots"),
                    ));
                }
                let mut activation_values = BTreeMap::new();
                for (key, start) in activation_roots {
                    let (window_initial, inner) = root
                        .activations
                        .get(&key)
                        .ok_or(ProbabilityDocumentError::Malformed)?;
                    let (checked, checked_initial) = super::timed::check_window_from_activation(
                        system, claims, item, inner, start, reference, limits, cancel, work,
                    )?;
                    if &checked_initial != window_initial {
                        return Err(ProbabilityDocumentError::Malformed);
                    }
                    let value = match checked {
                        ExactProbabilityCertificateCheck::Accepted(accepted) => {
                            accepted.value().clone()
                        }
                        ExactProbabilityCertificateCheck::Rejected(rejection) => {
                            return Ok(ExactProbabilityCertificateCheck::Rejected(rejection));
                        }
                        _ => return Err(ProbabilityDocumentError::Malformed),
                    };
                    activation_values.insert(key, value);
                }
                let objective = match bound {
                    Bound::AtLeast(_) => ProbabilityObjective::Minimum,
                    Bound::AtMost(_) => ProbabilityObjective::Maximum,
                };
                let value = super::timed::check_window_reset(
                    prefix_graph,
                    &activation_values,
                    root.reset.value.as_ref(),
                    &root.reset.values,
                    &root.reset.policy,
                    &root.reset.ranking,
                    objective,
                    &mut meter,
                    cancel,
                )?;
                if value.is_some() {
                    any_activated = true;
                }
                if let Some(value) = &value {
                    if enforce_bound && !meets(bound, value) {
                        return Ok(reject(
                            ProbabilityCertificateRule::ThresholdMissed,
                            ProbabilityCertificateLocus::ProductState(root.initial.clone()),
                        ));
                    }
                    let worse = match (&least, bound) {
                        (None, _) => true,
                        (Some(known), Bound::AtLeast(_)) => value < known,
                        (Some(known), Bound::AtMost(_)) => value > known,
                    };
                    if worse {
                        least = Some(value.clone());
                    }
                }
                coverage.push((initial_index, value));
                bindings.push(over_reference.cloned());
                instance_values.push(Some(reference.clone()));
            }
        }
    }
    if !by_identity.is_empty() {
        return Ok(reject(
            ProbabilityCertificateRule::Malformed,
            ProbabilityCertificateLocus::Member("roots"),
        ));
    }
    let side = match bound {
        Bound::AtLeast(_) => ProbabilityBoundSide::AtLeast,
        Bound::AtMost(_) => ProbabilityBoundSide::AtMost,
    };
    let Some(value) = least else {
        if any_activated {
            return Err(ProbabilityDocumentError::Malformed);
        }
        return Ok(ExactProbabilityCertificateCheck::AcceptedVacuous(
            ProbabilityValueFreeAcceptance {
                document: bytes.into(),
                side,
            },
        ));
    };
    Ok(ExactProbabilityCertificateCheck::Accepted(
        ExactProbabilityAcceptance {
            initial_values: Some(CheckedInitialValues {
                values: coverage,
                bindings,
                instances: instance_values,
            }),
            bound: None,
            policy: Vec::new(),
            value,
            side,
            certificate: ExactProbabilityCertificate { values: Vec::new() },
            document: Some(bytes.into()),
        },
    ))
}

/// Whether the claim `item` names is read under a scheduler choice rather
/// than a workload that leaves none.
fn free_scheduler(
    system: &ModelSystem<'_>,
    claims: &[CheckedProbabilisticClaim],
    item: &ObligationIdentity,
    cancel: &Cancel,
) -> Result<bool, ProbabilityDocumentError> {
    let claim = bind_claim(claims, item, cancel)?;
    Ok(claim_workload(system, claim)?.is_none())
}

#[cfg(test)]
mod window_root_tests {
    use super::*;
    use filament_exact::{
        EffectiveId, Integer, NodeKey, ObjectId, OriginalDeclarationKey, PathSegment, Rational,
        UniverseId,
    };
    use ix_trace_rs::trace;

    fn key(tag: u8) -> ProbabilityProductKey {
        ProbabilityProductKey::from_canonical_bytes(vec![tag])
    }

    fn value(numerator: i64, denominator: i64) -> Rational {
        Rational::new(Integer::from(numerator), Integer::from(denominator)).unwrap()
    }

    fn instance(name: &str) -> ObjectReference {
        ObjectReference::new(
            UniverseId::new(
                NodeKey::new("test/timed", vec![PathSegment::Text("Call".into())], 0).unwrap(),
            ),
            EffectiveId::new(None, OriginalDeclarationKey::new("test/timed", "Call")),
            ObjectId::new(name).unwrap(),
        )
    }

    fn root(instance: ObjectReference, result: Rational) -> OnEachWindowRoot {
        OnEachWindowRoot {
            initial_index: 0,
            initial: key(0),
            over: None,
            instance,
            activations: Vec::new(),
            reset: OnEachWindowReset {
                value: Some(result.clone()),
                values: vec![ExactProbabilityValue {
                    state: key(1),
                    value: result,
                }],
                policy: Vec::new(),
                ranking: Vec::new(),
            },
        }
    }

    #[trace("TC-709", "FR-204-AC-57")]
    #[test]
    fn timed_window_roots_keep_distinct_instance_values_through_wire_and_checker_mapping() {
        let identity = ObligationIdentity::new(
            NodeKey::new("test/timed", vec![PathSegment::Text("Probe".into())], 0).unwrap(),
            None,
            0,
        );
        let document = OnEachWindowDocument {
            identity: identity.clone(),
            roots: vec![
                root(instance("c"), value(1, 4)),
                root(instance("d"), value(3, 4)),
            ],
        };
        let cancel = Cancel::new();
        let bytes = write_on_each_window_document(
            &document,
            ProbabilityDocumentLimits {
                bytes: 1_000_000,
                storage_bytes: 8_000_000,
                states: 100,
                edges: 100,
                scalar_bits: 128,
                accounting: crate::AccountingLimits::default().0,
            },
            &cancel,
        )
        .unwrap();
        let wire: WireOnEachWindow = serde_json::from_slice(&bytes).unwrap();
        assert_eq!(identity_of(wire.identity).unwrap(), identity);
        let wire_values = wire
            .roots
            .iter()
            .map(|root| {
                (
                    root.instance.clone(),
                    root.reset.value.as_ref().map(|ratio| {
                        (
                            ratio.numerator.parse::<i64>().unwrap(),
                            ratio.denominator.parse::<i64>().unwrap(),
                        )
                    }),
                )
            })
            .collect::<BTreeMap<_, _>>();
        let c = fsl_eval::simulation::model::reference_canonical_text(&instance("c")).unwrap();
        let d = fsl_eval::simulation::model::reference_canonical_text(&instance("d")).unwrap();
        assert_eq!(wire_values[&c], Some((1, 4)));
        assert_eq!(wire_values[&d], Some((3, 4)));

        let decoded = |name: &str, result: Rational| {
            let reference = instance(name);
            DecodedWindowRoot {
                initial_index: 0,
                initial: key(0),
                over: None,
                instance: fsl_eval::simulation::model::reference_canonical_text(&reference)
                    .unwrap(),
                activations: BTreeMap::new(),
                reset: DecodedWindowReset {
                    value: Some(result.clone()),
                    values: vec![ExactProbabilityValue {
                        state: key(1),
                        value: result,
                    }],
                    policy: BTreeMap::new(),
                    ranking: BTreeMap::new(),
                },
            }
        };
        let mapped =
            map_window_roots(vec![decoded("c", value(1, 4)), decoded("d", value(3, 4))]).unwrap();
        assert_eq!(mapped.len(), 2);
        assert_eq!(mapped[&(0, None, c)].reset.value, Some(value(1, 4)));
        assert_eq!(mapped[&(0, None, d)].reset.value, Some(value(3, 4)));
    }

    #[trace("TC-709", "FR-204-AC-57")]
    #[test]
    fn timed_window_root_mapping_rejects_duplicate_instance_identity() {
        let instance_c = instance("c");
        let c = fsl_eval::simulation::model::reference_canonical_text(&instance_c).unwrap();
        let decoded = |result: Rational| DecodedWindowRoot {
            initial_index: 0,
            initial: key(0),
            over: None,
            instance: c.clone(),
            activations: BTreeMap::new(),
            reset: DecodedWindowReset {
                value: Some(result.clone()),
                values: vec![ExactProbabilityValue {
                    state: key(1),
                    value: result,
                }],
                policy: BTreeMap::new(),
                ranking: BTreeMap::new(),
            },
        };
        assert!(map_window_roots(vec![decoded(value(1, 4)), decoded(value(3, 4))]).is_err());
    }
}
