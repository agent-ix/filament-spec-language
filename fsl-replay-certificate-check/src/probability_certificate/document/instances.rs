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
//! Known refusals (settled `unsupported`, never a verdict): a workload with
//! free delays, statistical evidence, a form other than unbounded
//! `eventually`, timed claims and fairness sets.

use super::refutation::{copy_draw, copy_scheduled, state_key_error};
use super::*;
use crate::probability_certificate::positive;
use filament_canonical::Encode;
use filament_checked::model::state_graph::StatePredicate;
use filament_semantic_value::model_transition::ModelTransition;
use fsl_eval::simulation::model::{ScheduledIdentity, TransitionId, WeightedStep};
use ix_trace_rs::implements;
use std::cell::RefCell;
use std::cmp::Ordering;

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
#[derive(Debug)]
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
#[derive(Debug)]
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
#[derive(Debug)]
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
    let own_bounds = ProbabilityBounds::new(&limits, cancel);
    let check = ProbabilityCheck::start(&own_bounds);
    let meter = &check;
    // The reader orders roots by the decoded initial key; base64url text order
    // does not preserve byte order.
    let text = |reference: &ObjectReference| {
        fsl_eval::simulation::model::reference_canonical_text(reference)
            .map_err(|_| ProbabilityDocumentError::Malformed)
    };
    let mut sources = Vec::with_capacity(document.roots.len());
    for root in &document.roots {
        let over = root.over.as_ref().map(text).transpose()?;
        sources.push((
            root.initial_index,
            &root.initial,
            over,
            text(&root.instance)?,
            root,
        ));
    }
    sources.sort_by(|left, right| {
        (left.0, left.1, &left.2, &left.3).cmp(&(right.0, right.1, &right.2, &right.3))
    });
    let roots = sources
        .into_iter()
        .map(|(_, _, _, _, root)| {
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
                    value: root
                        .reset
                        .value
                        .as_ref()
                        .map(|value| -> Result<_, ProbabilityDocumentError> {
                            Ok(WireRational {
                                numerator: meter
                                    .integer_text(value.numerator())?
                                    .as_str()
                                    .to_owned(),
                                denominator: meter
                                    .integer_text(value.denominator())?
                                    .as_str()
                                    .to_owned(),
                            })
                        })
                        .transpose()?,
                    values: {
                        let mut rows = root.reset.values.iter().collect::<Vec<_>>();
                        rows.sort_by(|left, right| left.state.cmp(&right.state));
                        rows.into_iter()
                            .map(|row| {
                                Ok(WireValue {
                                    state: URL_SAFE_NO_PAD.encode(row.state.as_bytes()),
                                    value: WireRational {
                                        numerator: meter
                                            .integer_text(row.value.numerator())?
                                            .as_str()
                                            .to_owned(),
                                        denominator: meter
                                            .integer_text(row.value.denominator())?
                                            .as_str()
                                            .to_owned(),
                                    },
                                })
                            })
                            .collect::<Result<Vec<_>, ProbabilityDocumentError>>()?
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
            node_id: serde_json::value::to_raw_value(&meter.kernel(
                fsl_foundation::node_wire::node_key_to_json(
                    document.identity.node(),
                    meter.bounds(),
                    meter.storage(),
                ),
            )?)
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
type ScheduledChoice = (Option<ScheduledIdentity>, Vec<(Key, Rational)>);
type OptimumGraph = (BTreeMap<Key, Rational>, BTreeMap<Key, u64>);
type ResetAction = (Vec<(Key, Rational)>, bool);
type RootActions = BTreeMap<Key, BTreeMap<Key, Vec<ResetAction>>>;

/// One positive-probability step of an instance's phase graph.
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
    choices: Vec<Vec<(Key, Rational)>>,
    choice_ids: Vec<Option<ScheduledIdentity>>,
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
    initial_index: usize,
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
    fn storage(
        &mut self,
        bytes: usize,
        limits: ProbabilityDocumentLimits,
    ) -> Result<(), ProbabilityDocumentError> {
        let actual = self
            .storage
            .saturating_add(u64::try_from(bytes).unwrap_or(u64::MAX));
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

    fn state(
        &mut self,
        key: &Key,
        limits: ProbabilityDocumentLimits,
    ) -> Result<(), ProbabilityDocumentError> {
        self.states = self.states.saturating_add(1);
        if self.states > limits.states {
            return Err(ExactProbabilityGraphError::LimitReached.into());
        }
        self.storage(key.as_bytes().len(), limits)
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
    guard: Option<&'a filament_checked::model::probabilistic::CheckedPredicate>,
    target: &'a filament_checked::model::probabilistic::CheckedPredicate,
    bound: &'a Bound,
    workload: Option<&'a Workload>,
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
    if !claim.activation().is_each() {
        return Err(ProbabilityDocumentError::Unsupported);
    }
    Ok(claim)
}

fn subject<'a>(
    system: &ModelSystem<'a>,
    claims: &'a [CheckedProbabilisticClaim],
    item: &ObligationIdentity,
    cancel: &Cancel,
    meter: &ProbabilityCheck<'_>,
) -> Result<Subject<'a>, ProbabilityDocumentError> {
    admit(system, each_claim(system, claims, item, cancel)?, meter)
}

/// The `on-each-reachability/v1` profile's admission of `claim` (FR-875
/// "Profile boundary"): anything outside it is `Unsupported`.
fn admit<'a>(
    system: &ModelSystem<'a>,
    claim: &'a CheckedProbabilisticClaim,
    meter: &ProbabilityCheck<'_>,
) -> Result<Subject<'a>, ProbabilityDocumentError> {
    let ProbForm::Reach {
        bound,
        target: ReachTarget::Eventually(target),
    } = &claim.form()
    else {
        return Err(ProbabilityDocumentError::Unsupported);
    };
    let Some(value_type) = claim.activation().value_type() else {
        return Err(ProbabilityDocumentError::Unsupported);
    };
    if !claim.fairness().is_empty()
        || fsl_semantics::check::temporal_profile_from_identity(claim.profile().identity())
            != Some(filament_checked::model::temporal::TemporalProfile::InfiniteTrace)
        || !super::refutation::untimed(system, claim, meter)?
    {
        return Err(ProbabilityDocumentError::Unsupported);
    }
    let workload = claim_workload(system, claim)?;
    if workload.is_none() && !claim.fairness().is_empty() {
        return Err(ProbabilityDocumentError::Unsupported);
    }
    Ok(Subject {
        claim,
        guard: claim.activation().guard(),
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
    meter: &ProbabilityCheck<'_>,
) -> Result<Vec<(ModelInstance, ObjectReference)>, ProbabilityDocumentError> {
    let filament_exact::ValueType::Reference(object) = value_type else {
        return Err(ExactProbabilityGraphError::UnsupportedBinding.into());
    };
    // FR-125 "Instancing": the one derivation. A claim with no instance is
    // settled by `instancing_outcome` before any route reads its instances.
    let instances = system
        .instances(value_type, meter.bounds(), meter.storage())
        .map_err(instance_graph_error)?;
    let mut result = Vec::new();
    meter.kernel(crate::certificate::exact_ops::growth(
        &mut result,
        instances.len(),
        meter,
    ))?;
    for instance in instances {
        let reference = system
            .written_reference(object.clone(), &instance, meter.bounds(), meter.storage())
            .map_err(|stop| meter.stop_record_error(stop))?
            .map_err(|_| ExactProbabilityGraphError::ExpansionRefused)?;
        result.push((instance, reference));
    }
    Ok(result)
}

#[implements("FR-875-AC-9", "FR-875-AC-10")]
fn holds<P: StatePredicate>(
    system: &ModelSystem<'_>,
    state: &ModelSimState,
    predicate: &P,
    over: Option<&ObjectReference>,
    instance: &ObjectReference,
    cancel: &Cancel,
    meter: &ProbabilityCheck<'_>,
) -> Result<bool, ProbabilityDocumentError> {
    use fsl_eval::simulation::model::PredicateReading;
    let mut readings = system
        .state_predicates_bound(
            state,
            &[(
                predicate,
                over,
                vec![filament_exact::Value::Reference(instance.clone())],
            )],
            &mut meter.ctx_mut(),
        )
        .map_err(|stop| super::timed::expansion_stop(meter, stop))?;
    poll(cancel)?;
    let reading = readings.pop().ok_or(ProbabilityDocumentError::Malformed)?;
    match reading {
        PredicateReading::True => Ok(true),
        PredicateReading::False => Ok(false),
        PredicateReading::Undefined { cause, .. } => {
            Err(ProbabilityDocumentError::UndefinedPredicate(cause))
        }
        PredicateReading::Refused(outcome) => Err(ProbabilityDocumentError::Build(Box::new(
            crate::ExactProbBuildIssue::PredicateShared(outcome),
        ))),
    }
}

/// The product key of `state` in `phase` for one instance.
struct PhaseKeyContext<'a, 's> {
    system: &'a ModelSystem<'s>,
    over: Option<&'a ObjectReference>,
    instance: &'a ObjectReference,
    state: &'a ModelSimState,
    phase: ActivationPhase,
    root: Option<usize>,
}

/// The caller's cancellation handle and the check that meters the work.
struct Checking<'a, 'c> {
    cancel: &'a Cancel,
    meter: &'a ProbabilityCheck<'c>,
}

fn phase_key(
    system: &ModelSystem<'_>,
    over: Option<&ObjectReference>,
    instance: &ObjectReference,
    state: &ModelSimState,
    phase: ActivationPhase,
    limits: ProbabilityDocumentLimits,
    checking: Checking<'_, '_>,
) -> Result<Key, ProbabilityDocumentError> {
    let Checking { cancel, meter } = checking;
    let mut storage_used = 0;
    phase_key_with_root(
        PhaseKeyContext {
            system,
            over,
            instance,
            state,
            phase,
            root: None,
        },
        limits,
        cancel,
        meter,
        &mut storage_used,
    )
}

fn phase_key_with_root(
    context: PhaseKeyContext<'_, '_>,
    limits: ProbabilityDocumentLimits,
    cancel: &Cancel,
    meter: &ProbabilityCheck<'_>,
    storage_used: &mut u64,
) -> Result<Key, ProbabilityDocumentError> {
    let PhaseKeyContext {
        system,
        over,
        instance,
        state,
        phase,
        root,
    } = context;
    let io = ProbabilityDocumentIoLimits {
        bytes: limits.bytes,
        storage_bytes: limits.storage_bytes,
    };
    let (model, _) = system
        .state_key(
            state,
            filament_semantic_value::identity_limits::IdentityLimits::default(),
            &meter.ctx(),
        )
        .map_err(|error| state_key_error(error, meter))?;
    let model_key = model_product_key(over, &model, None, io, cancel)?;
    let key = activated_product_key(&model_key, instance, phase, io, cancel)?;
    match root {
        Some(root) => key::with_root_index(&key, root, io, cancel, storage_used),
        None => Ok(key),
    }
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
    workload: Option<&Workload>,
    cancel: &Cancel,
    meter: &ProbabilityCheck<'_>,
) -> Result<Vec<WeightedStep>, ProbabilityDocumentError> {
    use fsl_eval::simulation::model::Unsteppable;
    let steps = if let Some(workload) = workload {
        let stepped = system
            .weighted_steps(state, workload, &mut meter.ctx_mut())
            .map_err(|stop| super::timed::expansion_stop(meter, stop))?;
        poll(cancel)?;
        stepped.map_err(|stop| {
            ProbabilityDocumentError::Build(Box::new(match stop {
                Unsteppable::NotMarkov(cause) => crate::ExactProbBuildIssue::NotMarkov(cause),
                Unsteppable::UndecidedSuccessor(_) => {
                    crate::ExactProbBuildIssue::UndecidedSuccessor
                }
            }))
        })?
    } else {
        let actions = system
            .actions(state, &mut meter.ctx_mut())
            .map_err(|stop| super::timed::expansion_stop(meter, stop))?
            .map_err(|_| ProbabilityDocumentError::Unsupported)?;
        let mut steps = Vec::new();
        for action in actions {
            for draw in action.draws {
                let Ok([(transition, post)]) = <[_; 1]>::try_from(draw.successors) else {
                    return Err(ProbabilityDocumentError::Unsupported);
                };
                steps.push(WeightedStep {
                    transition: TransitionId::Operation(transition),
                    identity: Some(
                        fsl_replay_base::product_action::copy_identity(
                            &action.identity,
                            meter.bounds(),
                            meter.storage(),
                        )
                        .map_err(|stop| meter.stop_error(stop))?,
                    ),
                    random: draw.random,
                    post,
                    probability: draw.probability,
                    rewards: draw.rewards,
                });
            }
        }
        steps
    };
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
        .filter(|step| !step.probability.is_zero())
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
    checking: Checking<'_, '_>,
) -> Result<WalkOutcome, ProbabilityDocumentError> {
    let Checking { cancel, meter } = checking;
    let (over, instance) = binding;
    let key = |state: &ModelSimState, active: bool| {
        phase_key(
            system,
            over,
            instance,
            state,
            phase_of(active),
            limits,
            Checking { cancel, meter },
        )
    };
    let activates = |state: &ModelSimState| match &subject.guard {
        Some(guard) => holds(system, state, *guard, over, instance, cancel, meter),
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
            match holds(
                system,
                &state,
                subject.target,
                over,
                instance,
                cancel,
                meter,
            ) {
                Ok(true) => {
                    states.insert(
                        at,
                        WalkState {
                            active,
                            terminal: Some(true),
                            edges: Vec::new(),
                            choices: Vec::new(),
                            choice_ids: Vec::new(),
                        },
                    );
                    continue;
                }
                Ok(false) => {}
                Err(ProbabilityDocumentError::UndefinedPredicate(cause)) => {
                    let trail = walk_path(&root, &at, &parents, &states, &models, system, meter)?;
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
        let steps = moves(system, &state, subject.workload, cancel, meter)?;
        if steps.is_empty() {
            states.insert(
                at,
                WalkState {
                    active,
                    terminal: Some(false),
                    edges: Vec::new(),
                    choices: Vec::new(),
                    choice_ids: Vec::new(),
                },
            );
            continue;
        }
        let mut edges = Vec::with_capacity(steps.len());
        let mut choices: Vec<ScheduledChoice> = Vec::new();
        for step in steps {
            poll(cancel)?;
            let (TransitionId::Operation(transition), Some(action)) =
                (step.transition, step.identity)
            else {
                return Err(ProbabilityDocumentError::Malformed);
            };
            let edge = Edge {
                to: key(&step.post, active)?,
                probability: meter.copy(&step.probability)?,
                action: copy_scheduled(&action, meter)?,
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
                        let trail =
                            walk_path(&root, &at, &parents, &states, &models, system, meter)?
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
            let choice_identity = subject.workload.is_none().then_some(action);
            if let Some((_, choice_edges)) = choices
                .iter_mut()
                .find(|(known, _)| *known == choice_identity)
            {
                choice_edges.push((to.clone(), step.probability));
            } else {
                choices.push((choice_identity, vec![(to.clone(), step.probability)]));
            }
            edges.push(Edge { to, ..edge });
        }
        let (choice_ids, choice_rows): (Vec<_>, Vec<_>) = choices.into_iter().unzip();
        states.insert(
            at,
            WalkState {
                active,
                terminal: None,
                edges,
                choice_ids,
                choices: choice_rows,
            },
        );
    }
    Ok(WalkOutcome::Complete(Walk {
        root,
        states,
        models,
    }))
}

/// An owned copy of a phase-graph step, under the check's bounds.
fn copy_edge(
    edge: &Edge,
    system: &ModelSystem<'_>,
    meter: &ProbabilityCheck<'_>,
) -> Result<Edge, ProbabilityDocumentError> {
    Ok(Edge {
        to: edge.to.clone(),
        probability: meter.copy(&edge.probability)?,
        action: copy_scheduled(&edge.action, meter)?,
        transition: system
            .clone_transition_within(
                &edge.transition,
                filament_semantic_value::identity_limits::IdentityLimits::default(),
                meter.bounds(),
                meter.storage(),
            )
            .map_err(|error| meter.key_refusal(error))?,
        draw: copy_draw(&edge.draw, meter)?,
    })
}

/// An owned copy of one phase-graph state, under the check's bounds.
fn copy_walk_state(
    state: &WalkState,
    system: &ModelSystem<'_>,
    meter: &ProbabilityCheck<'_>,
) -> Result<WalkState, ProbabilityDocumentError> {
    let mut edges = Vec::new();
    meter.kernel(crate::certificate::exact_ops::growth(
        &mut edges,
        state.edges.len(),
        meter,
    ))?;
    for edge in &state.edges {
        edges.push(copy_edge(edge, system, meter)?);
    }
    let mut choices = Vec::new();
    meter.kernel(crate::certificate::exact_ops::growth(
        &mut choices,
        state.choices.len(),
        meter,
    ))?;
    for choice in &state.choices {
        let mut rows = Vec::new();
        meter.kernel(crate::certificate::exact_ops::growth(
            &mut rows,
            choice.len(),
            meter,
        ))?;
        for (to, probability) in choice {
            rows.push((to.clone(), meter.copy(probability)?));
        }
        choices.push(rows);
    }
    let mut choice_ids = Vec::new();
    meter.kernel(crate::certificate::exact_ops::growth(
        &mut choice_ids,
        state.choice_ids.len(),
        meter,
    ))?;
    for identity in &state.choice_ids {
        choice_ids.push(
            identity
                .as_ref()
                .map(|identity| copy_scheduled(identity, meter))
                .transpose()?,
        );
    }
    Ok(WalkState {
        active: state.active,
        terminal: state.terminal,
        edges,
        choices,
        choice_ids,
    })
}

/// The canonical key bytes of `state`, or `None` when the state has no
/// encoding; a kernel stop is the error.
fn model_bytes(
    system: &ModelSystem<'_>,
    state: &ModelSimState,
    meter: &ProbabilityCheck<'_>,
) -> Result<Option<Vec<u8>>, ProbabilityDocumentError> {
    match system.state_key(
        state,
        filament_semantic_value::identity_limits::IdentityLimits::default(),
        &meter.ctx(),
    ) {
        Ok((bytes, _)) => Ok(Some(bytes)),
        Err(fsl_eval::simulation::StateKeyError::Encoding(_)) => Ok(None),
        Err(fsl_eval::simulation::StateKeyError::Stopped(stop)) => {
            Err(meter.stop_record_error(stop))
        }
        Err(fsl_eval::simulation::StateKeyError::NotAStop(failure)) => {
            Err(crate::state_key_failure(failure).into())
        }
    }
}

/// An owned copy of a model state, under the check's bounds.
fn copy_model(
    state: &ModelSimState,
    system: &ModelSystem<'_>,
    meter: &ProbabilityCheck<'_>,
) -> Result<ModelSimState, ProbabilityDocumentError> {
    system
        .clone_state_within(
            state,
            filament_semantic_value::identity_limits::IdentityLimits::default(),
            meter.bounds(),
            meter.storage(),
        )
        .map_err(|error| meter.key_refusal(error))
}

/// An owned copy of a phase graph, under the check's bounds.
fn copy_walk(
    walk: &Walk,
    system: &ModelSystem<'_>,
    meter: &ProbabilityCheck<'_>,
) -> Result<Walk, ProbabilityDocumentError> {
    let mut states = BTreeMap::new();
    for (key, state) in &walk.states {
        meter.poll()?;
        states.insert(key.clone(), copy_walk_state(state, system, meter)?);
    }
    let mut models = BTreeMap::new();
    for (key, model) in &walk.models {
        meter.poll()?;
        models.insert(key.clone(), copy_model(model, system, meter)?);
    }
    Ok(Walk {
        root: walk.root.clone(),
        states,
        models,
    })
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
    system: &ModelSystem<'_>,
    meter: &ProbabilityCheck<'_>,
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
        path.push((copy_edge(edge, system, meter)?, post.clone()));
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

fn canonical_initials(
    system: &ModelSystem<'_>,
    limits: ProbabilityDocumentLimits,
    cancel: &Cancel,
    meter: &ProbabilityCheck<'_>,
) -> Result<Vec<ModelSimState>, ProbabilityDocumentError> {
    let mut ordered = BTreeMap::new();
    let mut storage = 0_u64;
    let initials = system
        .try_initial(&mut meter.ctx_mut())
        .map_err(|stop| super::timed::expansion_stop(meter, stop))?;
    for state in initials {
        poll(cancel)?;
        let (key, _) = system
            .state_key(
                &state,
                filament_semantic_value::identity_limits::IdentityLimits::default(),
                &meter.ctx(),
            )
            .map_err(|error| state_key_error(error, meter))?;
        if !ordered.contains_key(&key) {
            let states = ordered.len().saturating_add(1);
            if states > limits.states {
                return Err(ExactProbabilityGraphError::LimitReached.into());
            }
            let actual = storage.saturating_add(u64::try_from(key.len()).unwrap_or(u64::MAX));
            if actual > limits.storage_bytes {
                return Err(exceeded(
                    ProbabilityDocumentLimit::StorageBytes,
                    limits.storage_bytes,
                    actual,
                ));
            }
            storage = actual;
            ordered.insert(key, state);
        }
    }
    Ok(ordered.into_values().collect())
}

impl Instances {
    /// Read the populations only; the claim's profile is not consulted.
    fn of(
        system: &ModelSystem<'_>,
        claim: &CheckedProbabilisticClaim,
        meter: &ProbabilityCheck<'_>,
    ) -> Result<Self, ProbabilityDocumentError> {
        let Some(value_type) = claim.activation().value_type() else {
            return Err(ProbabilityDocumentError::Unsupported);
        };
        let overs = match &claim.over() {
            None => vec![None],
            Some(over) => instances_of(system, over.1, meter)?
                .into_iter()
                .map(Some)
                .collect(),
        };
        Ok(Self {
            initials: system
                .try_initial(&mut meter.ctx_mut())
                .map_err(|stop| super::timed::expansion_stop(meter, stop))?,
            overs,
            each: instances_of(system, value_type, meter)?,
        })
    }
}

#[implements("FR-875-AC-9", "FR-875-AC-10")]
fn roots(
    system: &ModelSystem<'_>,
    subject: &Subject<'_>,
    limits: ProbabilityDocumentLimits,
    cancel: &Cancel,
    meter: &ProbabilityCheck<'_>,
) -> Result<RootsOutcome, ProbabilityDocumentError> {
    let instances = Instances::of(system, subject.claim, meter)?;
    roots_over(system, subject, &instances, limits, cancel, meter)
}

#[implements("FR-875-AC-9", "FR-875-AC-10")]
fn roots_over(
    system: &ModelSystem<'_>,
    subject: &Subject<'_>,
    instances: &Instances,
    limits: ProbabilityDocumentLimits,
    cancel: &Cancel,
    meter: &ProbabilityCheck<'_>,
) -> Result<RootsOutcome, ProbabilityDocumentError> {
    #[cfg(feature = "test-support")]
    crate::measurement_support::observe_probability_graph_build();
    let mut spent = Spent::default();
    let mut found = Vec::new();
    for (initial_index, start) in canonical_initials(system, limits, cancel, meter)?
        .iter()
        .enumerate()
    {
        for over in &instances.overs {
            for (_, reference) in &instances.each {
                let walked = walk(
                    system,
                    subject,
                    start,
                    (over.as_ref().map(|(_, reference)| reference), reference),
                    limits,
                    &mut spent,
                    Checking { cancel, meter },
                )?;
                let walk = match walked {
                    WalkOutcome::Complete(walk) => walk,
                    WalkOutcome::Undefined(read) => {
                        let item = crate::probability_certificate::probabilistic_claim_identity(
                            crate::probability_certificate::claim_occurrence(system, subject.claim),
                        )
                        .map_err(|_| ProbabilityDocumentError::Malformed)?;
                        return Ok(RootsOutcome::Undefined(Box::new(undefined_witness(
                            system,
                            &item,
                            start,
                            over.as_ref().map(|(_, reference)| reference.clone()),
                            reference.clone(),
                            *read,
                            meter,
                        )?)));
                    }
                };
                found.push(Root {
                    initial_index,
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
    meter: &ProbabilityCheck<'_>,
) -> Result<ProbabilityUndefinedWitness, ProbabilityDocumentError> {
    let position = u64::try_from(read.trail.len()).unwrap_or(u64::MAX);
    let state_key = system
        .state_key(
            &read.state,
            filament_semantic_value::identity_limits::IdentityLimits::default(),
            &meter.ctx(),
        )
        .map_err(|error| state_key_error(error, meter))?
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
                elapsed: meter.integer(0)?,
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

struct Arith<'a, 'c> {
    meter: &'a ProbabilityCheck<'c>,
    cancel: &'a Cancel,
    limits: ProbabilityDocumentLimits,
}

impl Arith<'_, '_> {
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
            (Part::Denominator, true, _) | (Part::Numerator, true, Some(true)) => {
                self.meter.integer(1)
            }
            (_, _, Some(_)) => self.meter.integer(0),
            (_, _, None) => {
                let mut sum = self.meter.integer(0)?;
                let mut mass = self.meter.integer(0)?;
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
                if mass != self.meter.integer(1)? {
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
    arith: &mut Arith<'_, '_>,
) -> Result<(Rows, Rows, BTreeMap<Key, u64>), ProbabilityDocumentError> {
    #[cfg(feature = "test-support")]
    crate::measurement_support::observe_probability_solve();
    let mut numerator = Rows::new();
    let mut denominator = Rows::new();
    let mut heights: BTreeMap<Key, u64> = BTreeMap::new();
    let meter = arith.meter;
    let row = |rows: &Rows, target: &Key| {
        meter.copy(
            rows.get(target)
                .ok_or(ProbabilityDocumentError::Malformed)?,
        )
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
    arith: &mut Arith<'_, '_>,
) -> Result<Option<Rational>, ProbabilityDocumentError> {
    let (Some(upper), Some(lower)) = (numerator.get(root), denominator.get(root)) else {
        return Err(ProbabilityDocumentError::Malformed);
    };
    if lower.is_zero() {
        return Ok(None);
    }
    arith
        .apply(filament_exact::RationalArithmetic::Divide(upper, lower))
        .map(Some)
}

fn meets(
    bound: &Bound,
    value: &Rational,
    meter: &ProbabilityCheck<'_>,
) -> Result<bool, ProbabilityDocumentError> {
    match bound {
        Bound::AtLeast(threshold) => meter.ge(value, threshold),
        Bound::AtMost(threshold) => meter.le(value, threshold),
    }
}

fn rows_of(
    rows: &Rows,
    meter: &ProbabilityCheck<'_>,
) -> Result<Vec<ExactProbabilityValue>, ProbabilityDocumentError> {
    let mut copies = Vec::new();
    meter.kernel(crate::certificate::exact_ops::growth(
        &mut copies,
        rows.len(),
        meter,
    ))?;
    for (state, value) in rows {
        copies.push(ExactProbabilityValue {
            state: state.clone(),
            value: meter.copy(value)?,
        });
    }
    Ok(copies)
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
/// This checker-owned result is derived independently under FR-1051.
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
    work: Option<&ProbabilityCheck<'_>>,
) -> Result<OnEachOutcome, ProbabilityDocumentError> {
    let own_bounds = ProbabilityBounds::new(&limits, cancel);
    ProbabilityCheck::within(work, &own_bounds, |meter| {
        let claim = each_claim(system, claims, item, cancel)?;
        // No initial state, then no instance, settle before the profile is
        // admitted (FR-125 "Instancing", FR-875-AC-1).
        match super::super::instancing_outcome(system, claim, &mut meter.ctx_mut())? {
            Some(super::super::ExactProbabilityCertificateCheck::NoInitialState) => {
                return Ok(OnEachOutcome::NoInitialState)
            }
            Some(_) => return Ok(OnEachOutcome::NoInstance),
            None => {}
        }
        let instances = Instances::of(system, claim, meter)?;
        let subject = admit(system, claim, meter)?;
        let found = match roots_over(system, &subject, &instances, limits, cancel, meter)? {
            RootsOutcome::Complete(found) => found,
            RootsOutcome::Undefined(evidence) => return Ok(OnEachOutcome::Undefined { evidence }),
        };
        if subject.workload.is_none() {
            return reset_optimum_outcome(
                system,
                item,
                &subject,
                &found,
                limits,
                cancel,
                Some(meter),
            );
        }
        let mut arith = Arith {
            meter,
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
                .map(|value| meets(subject.bound, value, meter))
                .transpose()?
                .is_some_and(|met| !met)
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
                    numerator: &rows_of(&numerator, meter)?,
                    denominator: &rows_of(&denominator, meter)?,
                    ranking: &ranking,
                }),
                limits,
                cancel,
                meter,
            )?
        } else {
            encode(item, None, limits, cancel, meter)?
        };
        Ok(OnEachOutcome::Holds { document })
    })
}

#[implements("FR-875-AC-3", "FR-875-AC-4")]
fn reset_optimum_outcome(
    system: &ModelSystem<'_>,
    item: &ObligationIdentity,
    subject: &Subject<'_>,
    roots: &[Root],
    limits: ProbabilityDocumentLimits,
    cancel: &Cancel,
    work: Option<&ProbabilityCheck<'_>>,
) -> Result<OnEachOutcome, ProbabilityDocumentError> {
    #[cfg(feature = "test-support")]
    crate::measurement_support::observe_probability_solve();
    let minimum = matches!(subject.bound, Bound::AtLeast(_));
    let mut post_values = BTreeMap::new();
    let mut post_ranks = BTreeMap::new();
    let mut reset_values = BTreeMap::new();
    let mut reset_ranks = BTreeMap::new();
    let mut reset_policy = BTreeMap::new();
    let mut any_activation = false;
    let own_bounds = ProbabilityBounds::new(&limits, cancel);
    ProbabilityCheck::within(work, &own_bounds, |meter| {
        let reset_meter = meter;
        let mut reset_process = false;
        let mut failing: Option<&Root> = None;
        for root in roots {
            let starts_waiting = root
                .walk
                .states
                .get(&root.walk.root)
                .is_some_and(|state| !state.active);
            if starts_waiting && can_activate(&root.walk, &root.walk.root, cancel)? {
                reset_process = true;
            }
        }
        let initial_count = roots
            .iter()
            .map(|root| root.initial_index)
            .collect::<BTreeSet<_>>()
            .len();
        let root_qualified = initial_count > 1 && reset_process;
        let mut indexed_spent = Spent::default();
        if root_qualified {
            for root in roots {
                for key in root.walk.states.keys() {
                    indexed_spent.state(key, limits)?;
                }
            }
        }
        for root in roots {
            poll(cancel)?;
            let starts_waiting = root
                .walk
                .states
                .get(&root.walk.root)
                .is_some_and(|state| !state.active);
            if starts_waiting && !can_activate(&root.walk, &root.walk.root, cancel)? {
                continue;
            }
            let walk = if root_qualified {
                indexed_walk(
                    &root.walk,
                    root.initial_index,
                    limits,
                    &mut indexed_spent,
                    cancel,
                    meter,
                    system,
                )?
            } else {
                copy_walk(&root.walk, system, meter)?
            };
            let (active_memo, active_ranks) =
                post_graph_optimum(&walk, minimum, limits, reset_meter, cancel)?;
            if walk
                .states
                .get(&walk.root)
                .is_some_and(|state| state.active)
            {
                if failing.is_none_or(|known| {
                    (
                        root.reference.object().as_str(),
                        &root.reference,
                        root.initial_index,
                    ) < (
                        known.reference.object().as_str(),
                        &known.reference,
                        known.initial_index,
                    )
                }) && active_memo
                    .get(&walk.root)
                    .map(|value| meets(subject.bound, value, meter))
                    .transpose()?
                    .is_some_and(|met| !met)
                {
                    failing = Some(root);
                }
                merge_root_rows(&mut post_values, active_memo)?;
                merge_root_rows(&mut post_ranks, active_ranks)?;
                any_activation = true;
                continue;
            }
            let result = reset_graph_optimum(
                ResetGraphContext {
                    system,
                    walk: &walk,
                    root: &walk.root,
                    post: &active_memo,
                    minimum,
                },
                limits,
                reset_meter,
                cancel,
            )?;
            if failing.is_none_or(|known| {
                (
                    root.reference.object().as_str(),
                    &root.reference,
                    root.initial_index,
                ) < (
                    known.reference.object().as_str(),
                    &known.reference,
                    known.initial_index,
                )
            }) && result.reaches_activation
                && result
                    .values
                    .get(&walk.root)
                    .map(|value| meets(subject.bound, value, meter))
                    .transpose()?
                    .is_some_and(|met| !met)
            {
                failing = Some(root);
            }
            merge_root_rows(&mut post_values, active_memo)?;
            merge_root_rows(&mut post_ranks, active_ranks)?;
            if result.reaches_activation {
                any_activation = true;
            }
            merge_root_rows(&mut reset_values, result.values)?;
            merge_root_rows(&mut reset_ranks, result.ranks)?;
            merge_root_rows(&mut reset_policy, result.policy)?;
        }
        if !any_activation {
            return Ok(OnEachOutcome::Holds {
                document: encode(item, None, limits, cancel, meter)?,
            });
        }
        let post_rows = rows_of(&post_values, meter)?;
        let post_rank_rows = post_ranks.into_iter().collect::<Vec<_>>();
        let reset_rows = rows_of(&reset_values, meter)?;
        let reset_rank_rows = reset_ranks.into_iter().collect::<Vec<_>>();
        let reset_policy_rows = reset_policy
            .into_iter()
            .map(|(key, action)| {
                let value = match action {
                    None => serde_json::json!(["reset"]),
                    Some(triple) => {
                        let triple = serde_json::from_slice::<serde_json::Value>(&triple)
                            .map_err(|_| ProbabilityDocumentError::Malformed)?;
                        serde_json::json!(["identity", triple])
                    }
                };
                Ok((key, value))
            })
            .collect::<Result<Vec<_>, ProbabilityDocumentError>>()?;
        let optimization = if minimum { "minimum" } else { "maximum" };
        let document = encode_optimum(
            OptimumDocumentRows {
                identity: item,
                optimization,
                post: &post_rows,
                post_ranks: &post_rank_rows,
                reset: &reset_rows,
                reset_ranks: &reset_rank_rows,
                reset_policy: &reset_policy_rows,
            },
            limits,
            cancel,
            meter,
        )?;
        if let Some(root) = failing {
            let subsystem = subsystem_from_bytes(&document, limits, cancel)?;
            return Ok(OnEachOutcome::Fails {
                evidence: Box::new(ProbabilisticCounterexample {
                    item: item.clone(),
                    binding: root.over.as_ref().map(|(_, reference)| reference.clone()),
                    instance: Some(root.reference.clone()),
                    initial: root.start.clone(),
                    initial_key: root.walk.root.clone(),
                    scheduler: Vec::new(),
                    paths: Vec::new(),
                    subsystem: Some(Box::new(subsystem)),
                }),
            });
        }
        Ok(OnEachOutcome::Holds { document })
    })
}

fn indexed_walk(
    source: &Walk,
    initial_index: usize,
    limits: ProbabilityDocumentLimits,
    spent: &mut Spent,
    cancel: &Cancel,
    meter: &ProbabilityCheck<'_>,
    system: &ModelSystem<'_>,
) -> Result<Walk, ProbabilityDocumentError> {
    let io = ProbabilityDocumentIoLimits {
        bytes: limits.bytes,
        storage_bytes: limits.storage_bytes,
    };
    let mut mapped = BTreeMap::new();
    for key in source.states.keys() {
        poll(cancel)?;
        spent.storage(key.as_bytes().len(), limits)?;
        let mut admission_used = spent.storage;
        let indexed = key::with_root_index(key, initial_index, io, cancel, &mut admission_used)?;
        spent.storage = admission_used;
        spent.state(&indexed, limits)?;
        mapped.insert(key.clone(), indexed);
    }
    let remap = |key: &Key| {
        mapped
            .get(key)
            .cloned()
            .ok_or(ProbabilityDocumentError::Malformed)
    };
    let mut states = BTreeMap::new();
    for (key, state) in &source.states {
        poll(cancel)?;
        let mut state = copy_walk_state(state, system, meter)?;
        for edge in &mut state.edges {
            let indexed = remap(&edge.to)?;
            spent.storage(indexed.as_bytes().len(), limits)?;
            edge.to = indexed;
        }
        for choice in &mut state.choices {
            for (to, _) in choice {
                let indexed = remap(to)?;
                spent.storage(indexed.as_bytes().len(), limits)?;
                *to = indexed;
            }
        }
        let indexed = remap(key)?;
        spent.storage(indexed.as_bytes().len(), limits)?;
        states.insert(indexed, state);
    }
    let mut models = BTreeMap::new();
    for (key, model) in &source.models {
        let indexed = remap(key)?;
        spent.storage(indexed.as_bytes().len(), limits)?;
        models.insert(indexed, copy_model(model, system, meter)?);
    }
    let root = remap(&source.root)?;
    spent.storage(root.as_bytes().len(), limits)?;
    Ok(Walk {
        root,
        states,
        models,
    })
}

fn merge_root_rows<T: Eq>(
    rows: &mut BTreeMap<Key, T>,
    additions: BTreeMap<Key, T>,
) -> Result<(), ProbabilityDocumentError> {
    for (key, value) in additions {
        if rows.get(&key).is_some_and(|previous| previous != &value) {
            // A canonical product row cannot encode two different root-local
            // reset values or policies for the same key.
            return Err(ProbabilityDocumentError::Unsupported);
        }
        rows.insert(key, value);
    }
    Ok(())
}

/// An owned copy of one action's weighted successors, under the check's bounds.
fn copy_rows(
    rows: &[(Key, Rational)],
    meter: &ProbabilityCheck<'_>,
) -> Result<Vec<(Key, Rational)>, ProbabilityDocumentError> {
    let mut copies = Vec::new();
    meter.kernel(crate::certificate::exact_ops::growth(
        &mut copies,
        rows.len(),
        meter,
    ))?;
    for (key, value) in rows {
        copies.push((key.clone(), meter.copy(value)?));
    }
    Ok(copies)
}

fn post_graph_optimum(
    walk: &Walk,
    minimum: bool,
    limits: ProbabilityDocumentLimits,
    meter: &ProbabilityCheck<'_>,
    cancel: &Cancel,
) -> Result<OptimumGraph, ProbabilityDocumentError> {
    let active = walk
        .states
        .iter()
        .filter_map(|(key, state)| state.active.then_some(key.clone()))
        .collect::<BTreeSet<_>>();
    let mut choices = BTreeMap::new();
    let mut targets = BTreeSet::new();
    let mut zero = BTreeSet::new();
    let mut edges = 0_u64;
    for key in &active {
        poll(cancel)?;
        let state = walk
            .states
            .get(key)
            .ok_or(ProbabilityDocumentError::Malformed)?;
        match state.terminal {
            Some(true) => {
                targets.insert(key.clone());
            }
            Some(false) => {
                zero.insert(key.clone());
            }
            None => {
                let mut state_choices = Vec::new();
                for choice in &state.choices {
                    poll(cancel)?;
                    let mut mass = meter.integer(0)?;
                    for (to, probability) in choice {
                        poll(cancel)?;
                        if !active.contains(to) || probability.is_zero() {
                            return Err(ProbabilityDocumentError::Malformed);
                        }
                        mass = meter.add(&mass, probability)?;
                        edges = edges.saturating_add(1);
                    }
                    if mass != meter.integer(1)? {
                        return Err(ProbabilityDocumentError::Malformed);
                    }
                    state_choices.push(copy_rows(choice, meter)?);
                }
                if state_choices.is_empty() {
                    return Err(ProbabilityDocumentError::Malformed);
                }
                choices.insert(key.clone(), state_choices);
            }
        }
    }
    if active.len() > limits.states || edges > limits.edges as u64 {
        return Err(ProbabilityDocumentError::Limit {
            limit: if active.len() > limits.states {
                ProbabilityDocumentLimit::States
            } else {
                ProbabilityDocumentLimit::Edges
            },
            bound: if active.len() > limits.states {
                limits.states as u64
            } else {
                limits.edges as u64
            },
            actual: if active.len() > limits.states {
                active.len() as u64
            } else {
                edges
            },
        });
    }
    // Compute qualitative zero states first. For minimum reachability, a
    // state has value zero when some action can remain entirely in a
    // non-target set; start from every non-target state to retain end
    // components such as a self-loop that avoids the target forever.
    // for maximum, it is zero when no action graph path reaches a target.
    if minimum {
        zero.extend(active.difference(&targets).cloned());
        loop {
            poll(cancel)?;
            let mut removed = Vec::new();
            for (key, actions) in &choices {
                poll(cancel)?;
                if !zero.contains(key) {
                    continue;
                }
                if !actions
                    .iter()
                    .any(|action| action.iter().all(|(to, _)| zero.contains(to)))
                {
                    removed.push(key.clone());
                }
            }
            if removed.is_empty() {
                break;
            }
            for key in removed {
                zero.remove(&key);
            }
        }
    } else {
        let mut can_reach = targets.clone();
        loop {
            poll(cancel)?;
            let mut changed = false;
            for (key, actions) in &choices {
                poll(cancel)?;
                if can_reach.contains(key)
                    || actions
                        .iter()
                        .any(|action| action.iter().any(|(to, _)| can_reach.contains(to)))
                {
                    changed |= can_reach.insert(key.clone());
                }
            }
            if !changed {
                break;
            }
        }
        zero.extend(active.difference(&can_reach).cloned());
    }
    let positive = active
        .difference(&zero)
        .filter(|key| !targets.contains(*key))
        .cloned()
        .collect::<BTreeSet<_>>();
    let mut values = BTreeMap::new();
    for key in &zero {
        values.insert(key.clone(), meter.integer(0)?);
    }
    for key in &targets {
        values.insert(key.clone(), meter.integer(1)?);
    }
    let mut ranks = zero
        .iter()
        .chain(targets.iter())
        .cloned()
        .map(|key| (key, 0_u64))
        .collect::<BTreeMap<_, _>>();
    if positive.is_empty() {
        return Ok((values, ranks));
    }

    // Build a proper seed strategy from CE-3 progress ranks. Every action
    // at a positive minimum state must progress; maximum needs one such action.
    let mut policy = BTreeMap::new();
    loop {
        poll(cancel)?;
        let mut changed = false;
        for key in &positive {
            poll(cancel)?;
            if ranks.contains_key(key) {
                continue;
            }
            let actions = choices
                .get(key)
                .ok_or(ProbabilityDocumentError::Malformed)?;
            let selected = actions.iter().enumerate().find_map(|(index, action)| {
                let has_progress = action.iter().any(|(to, probability)| {
                    !probability.is_zero()
                        && (positive.contains(to) || targets.contains(to))
                        && ranks.contains_key(to)
                });
                has_progress.then_some(index)
            });
            if let Some(index) = selected {
                let progress_rank = actions[index]
                    .iter()
                    .filter_map(|(to, probability)| {
                        (!probability.is_zero() && (positive.contains(to) || targets.contains(to)))
                            .then(|| ranks.get(to).copied())
                            .flatten()
                    })
                    .min()
                    .ok_or(ProbabilityDocumentError::Malformed)?;
                if !minimum
                    || actions.iter().all(|action| {
                        action.iter().any(|(to, probability)| {
                            !probability.is_zero()
                                && ranks.contains_key(to)
                                && (positive.contains(to) || targets.contains(to))
                        })
                    })
                {
                    ranks.insert(key.clone(), progress_rank.saturating_add(1));
                    policy.insert(key.clone(), index);
                    changed = true;
                }
            }
        }
        if !changed {
            break;
        }
    }
    if positive.iter().any(|key| !policy.contains_key(key)) {
        return Err(ProbabilityDocumentError::Malformed);
    }
    let mut positive_choices = BTreeMap::new();
    for (key, actions) in choices.iter().filter(|(key, _)| positive.contains(*key)) {
        let mut copies = Vec::new();
        meter.kernel(crate::certificate::exact_ops::growth(
            &mut copies,
            actions.len(),
            meter,
        ))?;
        for action in actions {
            copies.push(copy_rows(action, meter)?);
        }
        positive_choices.insert(key.clone(), copies);
    }
    let mut iterations = 0_u64;
    loop {
        poll(cancel)?;
        iterations = iterations.saturating_add(1);
        meter.visit_edges(usize::try_from(edges.max(1)).unwrap_or(usize::MAX))?;
        if iterations > edges.saturating_mul(10_000).max(10_000) {
            return Err(ProbabilityDocumentError::Limit {
                limit: ProbabilityDocumentLimit::Edges,
                bound: limits.edges as u64,
                actual: iterations,
            });
        }
        values = evaluate_reset_policy(
            &positive,
            &positive_choices,
            &policy,
            &values,
            limits,
            meter,
            cancel,
        )?;
        let current = &values;
        let mut improved = false;
        for key in &positive {
            poll(cancel)?;
            let selected = *policy.get(key).ok_or(ProbabilityDocumentError::Malformed)?;
            let current_value = expectation_value(&choices[key][selected], current, meter)?;
            for (candidate, action) in choices[key].iter().enumerate() {
                poll(cancel)?;
                let candidate_value = expectation_value(action, current, meter)?;
                let better = if minimum {
                    meter.lt(&candidate_value, &current_value)?
                } else {
                    meter.gt(&candidate_value, &current_value)?
                };
                if !better {
                    continue;
                }
                let mut candidate_policy = policy.clone();
                candidate_policy.insert(key.clone(), candidate);
                if let Some(candidate_ranks) = proper_policy_ranks(
                    &positive,
                    &positive_choices,
                    &candidate_policy,
                    &targets,
                    meter,
                    cancel,
                )? {
                    policy = candidate_policy;
                    if !minimum {
                        ranks.extend(candidate_ranks);
                    }
                    improved = true;
                    break;
                }
            }
        }
        if !improved {
            break;
        }
    }
    for key in &positive {
        poll(cancel)?;
        let rank = ranks
            .get(key)
            .copied()
            .ok_or(ProbabilityDocumentError::Malformed)?;
        let progresses = |action: &Vec<(Key, Rational)>| {
            action.iter().any(|(to, probability)| {
                !probability.is_zero()
                    && values.get(to).is_some_and(|value| !value.is_zero())
                    && ranks.get(to).is_some_and(|next| *next < rank)
            })
        };
        let attained = if minimum {
            false
        } else {
            let mut found = false;
            for (index, action) in choices[key].iter().enumerate() {
                if policy.get(key) == Some(&index)
                    && progresses(action)
                    && expectation_value(action, &values, meter)? == values[key]
                {
                    found = true;
                    break;
                }
            }
            found
        };
        if (minimum && !choices[key].iter().all(progresses)) || (!minimum && !attained) {
            return Err(ProbabilityDocumentError::Malformed);
        }
    }
    Ok((values, ranks))
}

struct ResetSolution {
    reaches_activation: bool,
    values: BTreeMap<Key, Rational>,
    ranks: BTreeMap<Key, u64>,
    /// The selected identity's canonical triple octets per waiting state;
    /// `None` is Reset.
    policy: BTreeMap<Key, Option<Vec<u8>>>,
}

struct ResetGraphContext<'a, 's> {
    system: &'a ModelSystem<'s>,
    walk: &'a Walk,
    root: &'a Key,
    post: &'a BTreeMap<Key, Rational>,
    minimum: bool,
}

fn reset_graph_optimum(
    context: ResetGraphContext<'_, '_>,
    limits: ProbabilityDocumentLimits,
    meter: &ProbabilityCheck<'_>,
    cancel: &Cancel,
) -> Result<ResetSolution, ProbabilityDocumentError> {
    let ResetGraphContext {
        system,
        walk,
        root,
        post,
        minimum,
    } = context;
    let mut waiting = BTreeSet::from([root.clone()]);
    let mut stack = vec![root.clone()];
    while let Some(key) = stack.pop() {
        poll(cancel)?;
        let state = walk
            .states
            .get(&key)
            .ok_or(ProbabilityDocumentError::Malformed)?;
        for edge in &state.edges {
            if walk.states.get(&edge.to).is_some_and(|next| !next.active)
                && waiting.insert(edge.to.clone())
            {
                stack.push(edge.to.clone());
            }
        }
    }
    let mut activates = BTreeMap::new();
    for key in &waiting {
        activates.insert(key.clone(), can_activate(walk, key, cancel)?);
    }
    let reaches_activation = activates.get(root).copied().unwrap_or(false);
    let mut choices: BTreeMap<Key, Vec<Vec<(Key, Rational)>>> = BTreeMap::new();
    let mut choice_ids: BTreeMap<Key, Vec<Option<ScheduledIdentity>>> = BTreeMap::new();
    for key in &waiting {
        let state = walk
            .states
            .get(key)
            .ok_or(ProbabilityDocumentError::Malformed)?;
        let owner = root;
        if !activates[key] {
            choices.insert(key.clone(), vec![vec![(owner.clone(), meter.integer(1)?)]]);
            choice_ids.insert(key.clone(), vec![None]);
            continue;
        }
        let copy = copy_walk_state(state, system, meter)?;
        choices.insert(key.clone(), copy.choices);
        choice_ids.insert(key.clone(), copy.choice_ids);
    }
    let reset_eligible = waiting_end_component_members(&waiting, &choices, meter, cancel)?;
    for key in &reset_eligible {
        if !activates[key] {
            continue;
        }
        choices
            .get_mut(key)
            .ok_or(ProbabilityDocumentError::Malformed)?
            .push(vec![(root.clone(), meter.integer(1)?)]);
        choice_ids
            .get_mut(key)
            .ok_or(ProbabilityDocumentError::Malformed)?
            .push(None);
    }
    let targets = waiting
        .iter()
        .flat_map(|key| {
            walk.states
                .get(key)
                .into_iter()
                .flat_map(|state| state.edges.iter())
                .filter(|edge| walk.states.get(&edge.to).is_some_and(|next| next.active))
                .map(|edge| edge.to.clone())
        })
        .collect::<BTreeSet<_>>();
    let mut ranks = BTreeMap::new();
    let mut policy = BTreeMap::new();
    for target in &targets {
        ranks.insert(target.clone(), 0_u64);
    }
    loop {
        let mut changed = false;
        for key in &waiting {
            if ranks.contains_key(key) {
                continue;
            }
            let Some(actions) = choices.get(key) else {
                return Err(ProbabilityDocumentError::Malformed);
            };
            let selected = actions.iter().enumerate().find_map(|(index, action)| {
                action
                    .iter()
                    .filter_map(|(to, _)| ranks.get(to))
                    .min()
                    .copied()
                    .map(|rank| (index, rank))
            });
            if let Some((index, rank)) = selected {
                ranks.insert(key.clone(), rank.saturating_add(1));
                policy.insert(key.clone(), index);
                changed = true;
            }
        }
        if !changed {
            break;
        }
    }
    if !waiting.iter().all(|key| ranks.contains_key(key)) {
        return Err(ExactProbabilityGraphError::Cycle.into());
    }
    let mut values;
    // Proper policy iteration: each single-state improvement is retained
    // only when the selected policy still has a decreasing progress rank.
    for _ in 0..10_000 {
        values = evaluate_reset_policy(&waiting, &choices, &policy, post, limits, meter, cancel)?;
        let mut improved = false;
        for key in &waiting {
            let current = *policy.get(key).ok_or(ProbabilityDocumentError::Malformed)?;
            let current_value = expectation_value(&choices[key][current], &values, meter)?;
            for (candidate, action) in choices[key].iter().enumerate() {
                let next_value = expectation_value(action, &values, meter)?;
                let better = if minimum {
                    meter.lt(&next_value, &current_value)?
                } else {
                    meter.gt(&next_value, &current_value)?
                };
                if !better {
                    continue;
                }
                let mut candidate_policy = policy.clone();
                candidate_policy.insert(key.clone(), candidate);
                if let Some(candidate_ranks) = proper_policy_ranks(
                    &waiting,
                    &choices,
                    &candidate_policy,
                    &targets,
                    meter,
                    cancel,
                )? {
                    policy = candidate_policy;
                    ranks.extend(candidate_ranks);
                    improved = true;
                    break;
                }
            }
        }
        if !improved {
            break;
        }
    }
    values = evaluate_reset_policy(&waiting, &choices, &policy, post, limits, meter, cancel)?;
    let action_map = waiting
        .iter()
        .map(|key| {
            let selected = *policy.get(key).ok_or(ProbabilityDocumentError::Malformed)?;
            let ids = choice_ids
                .get(key)
                .ok_or(ProbabilityDocumentError::Malformed)?;
            let action = ids
                .get(selected)
                .ok_or(ProbabilityDocumentError::Malformed)?
                .as_ref()
                .map(|identity| reset_identity_triple(system, identity))
                .transpose()?;
            Ok((key.clone(), action))
        })
        .collect::<Result<BTreeMap<_, _>, ProbabilityDocumentError>>()?;
    Ok(ResetSolution {
        reaches_activation,
        values: {
            let mut kept = BTreeMap::new();
            for key in &waiting {
                if let Some(value) = values.remove(key) {
                    kept.insert(key.clone(), value);
                }
            }
            kept
        },
        ranks: waiting
            .iter()
            .filter_map(|key| ranks.get(key).copied().map(|rank| (key.clone(), rank)))
            .collect(),
        policy: action_map,
    })
}

fn evaluate_reset_policy(
    waiting: &BTreeSet<Key>,
    choices: &BTreeMap<Key, Vec<Vec<(Key, Rational)>>>,
    policy: &BTreeMap<Key, usize>,
    post: &BTreeMap<Key, Rational>,
    limits: ProbabilityDocumentLimits,
    meter: &ProbabilityCheck<'_>,
    cancel: &Cancel,
) -> Result<BTreeMap<Key, Rational>, ProbabilityDocumentError> {
    let keys = waiting.iter().cloned().collect::<Vec<_>>();
    let indices = keys
        .iter()
        .enumerate()
        .map(|(index, key)| (key.clone(), index))
        .collect::<BTreeMap<_, _>>();
    let size = keys.len();
    let cells = size
        .checked_mul(size.checked_add(1).ok_or(ProbabilityDocumentError::Limit {
            limit: ProbabilityDocumentLimit::StorageBytes,
            bound: limits.storage_bytes,
            actual: u64::MAX,
        })?)
        .ok_or(ProbabilityDocumentError::Limit {
            limit: ProbabilityDocumentLimit::StorageBytes,
            bound: limits.storage_bytes,
            actual: u64::MAX,
        })?;
    let matrix_storage = u64::try_from(cells)
        .ok()
        .and_then(|cells| cells.checked_mul(std::mem::size_of::<Rational>() as u64))
        .ok_or(ProbabilityDocumentError::Limit {
            limit: ProbabilityDocumentLimit::StorageBytes,
            bound: limits.storage_bytes,
            actual: u64::MAX,
        })?;
    let row_storage = u64::try_from(size)
        .ok()
        .and_then(|rows| rows.checked_mul(std::mem::size_of::<Vec<Rational>>() as u64))
        .ok_or(ProbabilityDocumentError::Limit {
            limit: ProbabilityDocumentLimit::StorageBytes,
            bound: limits.storage_bytes,
            actual: u64::MAX,
        })?;
    let actual_storage =
        matrix_storage
            .checked_add(row_storage)
            .ok_or(ProbabilityDocumentError::Limit {
                limit: ProbabilityDocumentLimit::StorageBytes,
                bound: limits.storage_bytes,
                actual: u64::MAX,
            })?;
    if actual_storage > limits.storage_bytes {
        return Err(ProbabilityDocumentError::Limit {
            limit: ProbabilityDocumentLimit::StorageBytes,
            bound: limits.storage_bytes,
            actual: actual_storage,
        });
    }
    let n = u64::try_from(size).unwrap_or(u64::MAX);
    let elimination_work = n
        .checked_mul(n)
        .and_then(|work| work.checked_mul(n.saturating_add(1)))
        .ok_or(ProbabilityDocumentError::Limit {
            limit: ProbabilityDocumentLimit::Edges,
            bound: u64::try_from(limits.edges).unwrap_or(u64::MAX),
            actual: u64::MAX,
        })?;
    meter.visit_edges(usize::try_from(elimination_work).unwrap_or(usize::MAX))?;
    let mut matrix = Vec::new();
    meter.kernel(crate::certificate::exact_ops::growth(
        &mut matrix,
        size,
        meter,
    ))?;
    for _ in 0..size {
        let mut row = Vec::new();
        meter.kernel(crate::certificate::exact_ops::growth(
            &mut row,
            size + 1,
            meter,
        ))?;
        for _ in 0..=size {
            row.push(meter.integer(0)?);
        }
        matrix.push(row);
    }
    for (row, key) in keys.iter().enumerate() {
        poll(cancel)?;
        matrix[row][row] = meter.integer(1)?;
        let selected = *policy.get(key).ok_or(ProbabilityDocumentError::Malformed)?;
        let action = choices
            .get(key)
            .and_then(|actions| actions.get(selected))
            .ok_or(ProbabilityDocumentError::Malformed)?;
        let mut mass = meter.integer(0)?;
        for (to, probability) in action {
            mass = meter.add(&mass, probability)?;
            if let Some(column) = indices.get(to) {
                matrix[row][*column] = meter.sub(&matrix[row][*column], probability)?;
            } else {
                let terminal = post.get(to).ok_or(ProbabilityDocumentError::Malformed)?;
                let term = meter.mul(probability, terminal)?;
                matrix[row][size] = meter.add(&matrix[row][size], &term)?;
            }
        }
        if mass != meter.integer(1)? {
            return Err(ProbabilityDocumentError::Malformed);
        }
    }
    for column in 0..size {
        poll(cancel)?;
        let pivot = (column..size)
            .find(|row| !matrix[*row][column].is_zero())
            .ok_or(ExactProbabilityGraphError::Cycle)?;
        matrix.swap(column, pivot);
        let divisor = meter.copy(&matrix[column][column])?;
        for value in matrix[column].iter_mut().skip(column) {
            poll(cancel)?;
            *value = meter.div(value, &divisor)?;
        }
        for row in 0..size {
            poll(cancel)?;
            if row == column || matrix[row][column].is_zero() {
                continue;
            }
            let factor = meter.copy(&matrix[row][column])?;
            for cell in column..=size {
                let term = meter.mul(&factor, &matrix[column][cell])?;
                matrix[row][cell] = meter.sub(&matrix[row][cell], &term)?;
            }
        }
    }
    let mut values = BTreeMap::new();
    for (key, value) in post {
        values.insert(key.clone(), meter.copy(value)?);
    }
    for (row, key) in keys.into_iter().enumerate() {
        values.insert(
            key,
            std::mem::replace(&mut matrix[row][size], meter.integer(0)?),
        );
    }
    Ok(values)
}

fn proper_policy_ranks(
    waiting: &BTreeSet<Key>,
    choices: &BTreeMap<Key, Vec<Vec<(Key, Rational)>>>,
    policy: &BTreeMap<Key, usize>,
    terminal: &BTreeSet<Key>,
    meter: &ProbabilityCheck<'_>,
    cancel: &Cancel,
) -> Result<Option<BTreeMap<Key, u64>>, ProbabilityDocumentError> {
    let mut ranks = terminal
        .iter()
        .cloned()
        .map(|key| (key, 0_u64))
        .collect::<BTreeMap<_, _>>();
    loop {
        poll(cancel)?;
        let mut changed = false;
        for key in waiting {
            poll(cancel)?;
            meter.visit_edges(usize::try_from(1_u64).unwrap_or(usize::MAX))?;
            if ranks.contains_key(key) {
                continue;
            }
            let Some(index) = policy.get(key) else {
                return Ok(None);
            };
            let Some(action) = choices.get(key).and_then(|actions| actions.get(*index)) else {
                return Ok(None);
            };
            let next = action
                .iter()
                .filter(|(_, probability)| !probability.is_zero())
                .filter_map(|(to, _)| ranks.get(to))
                .min()
                .copied();
            if let Some(next) = next {
                ranks.insert(key.clone(), next.saturating_add(1));
                changed = true;
            }
        }
        if !changed {
            break;
        }
    }
    Ok(waiting.iter().all(|key| ranks.contains_key(key)).then(|| {
        ranks
            .into_iter()
            .filter(|(key, _)| waiting.contains(key))
            .collect()
    }))
}

fn waiting_end_component_members(
    waiting: &BTreeSet<Key>,
    choices: &BTreeMap<Key, Vec<Vec<(Key, Rational)>>>,
    meter: &ProbabilityCheck<'_>,
    cancel: &Cancel,
) -> Result<BTreeSet<Key>, ProbabilityDocumentError> {
    fn reachable(
        start: &Key,
        choices: &BTreeMap<Key, Vec<Vec<(Key, Rational)>>>,
        candidate: &BTreeSet<Key>,
        meter: &ProbabilityCheck<'_>,
        cancel: &Cancel,
    ) -> Result<BTreeSet<Key>, ProbabilityDocumentError> {
        let mut seen = BTreeSet::from([start.clone()]);
        let mut stack = vec![start.clone()];
        while let Some(key) = stack.pop() {
            poll(cancel)?;
            charge_reset_graph_work(meter)?;
            for action in choices
                .get(&key)
                .ok_or(ProbabilityDocumentError::Malformed)?
            {
                charge_reset_graph_work(meter)?;
                if action.is_empty()
                    || action.iter().any(|(next, probability)| {
                        !probability.is_zero() && !candidate.contains(next)
                    })
                {
                    continue;
                }
                for (next, probability) in action {
                    charge_reset_graph_work(meter)?;
                    if !probability.is_zero() && seen.insert(next.clone()) {
                        stack.push(next.clone());
                    }
                }
            }
        }
        Ok(seen)
    }

    let mut eligible = BTreeSet::new();
    let mut candidates = vec![waiting.clone()];
    while let Some(mut candidate) = candidates.pop() {
        poll(cancel)?;
        loop {
            let mut retained = BTreeSet::new();
            for key in &candidate {
                poll(cancel)?;
                charge_reset_graph_work(meter)?;
                let actions = choices
                    .get(key)
                    .ok_or(ProbabilityDocumentError::Malformed)?;
                let mut has_closed_action = false;
                for action in actions {
                    let mut closed = !action.is_empty();
                    for (next, probability) in action {
                        charge_reset_graph_work(meter)?;
                        if !probability.is_zero() && !candidate.contains(next) {
                            closed = false;
                        }
                    }
                    has_closed_action |= closed;
                }
                if has_closed_action {
                    retained.insert(key.clone());
                }
            }
            if retained == candidate {
                break;
            }
            candidate = retained;
            if candidate.is_empty() {
                break;
            }
        }
        if candidate.is_empty() {
            continue;
        }
        let mut remaining = candidate.clone();
        let mut components = Vec::new();
        while let Some(seed) = remaining.iter().next().cloned() {
            let forward = reachable(&seed, choices, &candidate, meter, cancel)?;
            let mut component = BTreeSet::new();
            for key in &remaining {
                let back = reachable(key, choices, &candidate, meter, cancel)?;
                if forward.contains(key) && back.contains(&seed) {
                    component.insert(key.clone());
                }
            }
            if component.is_empty() {
                component.insert(seed);
            }
            remaining.retain(|key| !component.contains(key));
            components.push(component);
        }
        if components.len() == 1 && components[0] == candidate {
            eligible.extend(candidate);
        } else {
            candidates.extend(components);
        }
    }
    Ok(eligible)
}

fn charge_reset_graph_work(meter: &ProbabilityCheck<'_>) -> Result<(), ProbabilityDocumentError> {
    meter.visit()
}

fn can_activate(
    walk: &Walk,
    root: &Key,
    cancel: &Cancel,
) -> Result<bool, ProbabilityDocumentError> {
    let mut seen = BTreeSet::from([root.clone()]);
    let mut stack = vec![root.clone()];
    while let Some(key) = stack.pop() {
        poll(cancel)?;
        for edge in &walk
            .states
            .get(&key)
            .ok_or(ProbabilityDocumentError::Malformed)?
            .edges
        {
            if walk.states.get(&edge.to).is_some_and(|state| state.active) {
                return Ok(true);
            }
            if seen.insert(edge.to.clone()) {
                stack.push(edge.to.clone());
            }
        }
    }
    Ok(false)
}

fn expectation_value(
    edges: &[(Key, Rational)],
    values: &BTreeMap<Key, Rational>,
    meter: &ProbabilityCheck<'_>,
) -> Result<Rational, ProbabilityDocumentError> {
    let mut mass = meter.integer(0)?;
    let mut sum = meter.integer(0)?;
    for (key, probability) in edges {
        let value = values.get(key).ok_or(ProbabilityDocumentError::Malformed)?;
        sum = meter.add(&sum, &meter.mul(probability, value)?)?;
        mass = meter.add(&mass, probability)?;
    }
    if mass != meter.integer(1)? {
        return Err(ProbabilityDocumentError::Malformed);
    }
    Ok(sum)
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
    arith: &mut Arith<'_, '_>,
) -> Result<bool, ProbabilityDocumentError> {
    let one = arith.meter.integer(1)?;
    let rest = arith.apply(filament_exact::RationalArithmetic::Subtract(
        &one,
        not_activated,
    ))?;
    let share = match bound {
        Bound::AtLeast(threshold) => arith.apply(filament_exact::RationalArithmetic::Subtract(
            &one, threshold,
        ))?,
        Bound::AtMost(threshold) => arith.meter.copy(threshold)?,
    };
    let goal = arith.apply(filament_exact::RationalArithmetic::Multiply(&share, &rest))?;
    arith.meter.gt(violating, &goal)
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
    trail: Trail,
}

#[derive(Clone, Copy, Default)]
struct Trail {
    tail: Option<usize>,
    len: usize,
}

struct TrailNode<T> {
    parent: Option<usize>,
    edge: T,
}

impl Trail {
    fn append<T>(self, nodes: &mut Vec<TrailNode<T>>, edge: T) -> Self {
        let index = nodes.len();
        nodes.push(TrailNode {
            parent: self.tail,
            edge,
        });
        Self {
            tail: Some(index),
            len: self.len.saturating_add(1),
        }
    }
}

/// Take the most probable frontier node, the earliest on a tie. The ordering
/// is exact, so each comparison runs under the check's bounds.
fn pop_most_probable(
    frontier: &mut Vec<Frontier>,
    meter: &ProbabilityCheck<'_>,
) -> Result<Option<Frontier>, ProbabilityDocumentError> {
    let mut best: Option<usize> = None;
    for (index, node) in frontier.iter().enumerate() {
        best = Some(match best {
            None => index,
            Some(known) => {
                let ordering = meter
                    .cmp(&node.probability, &frontier[known].probability)?
                    .then(frontier[known].order.cmp(&node.order));
                if ordering == Ordering::Greater {
                    index
                } else {
                    known
                }
            }
        });
    }
    Ok(best.map(|index| frontier.swap_remove(index)))
}

fn evidence(
    system: &ModelSystem<'_>,
    root: &Root,
    bound: &Bound,
    item: &ObligationIdentity,
    max_paths: u64,
    arith: &mut Arith<'_, '_>,
) -> Result<ProbabilisticCounterexample, ProbabilityDocumentError> {
    let meter = arith.meter;
    let reachable = activatable(&root.walk, arith.cancel)?;
    let mut paths: Vec<Trail> = Vec::new();
    let mut violating = meter.integer(0)?;
    let mut not_activated = meter.integer(0)?;
    let mut order = 0_usize;
    let mut trails = Vec::<TrailNode<Edge>>::new();
    let mut frontier = vec![Frontier {
        probability: meter.integer(1)?,
        order,
        at: root.walk.root.clone(),
        trail: Trail::default(),
    }];
    // Most probable first; the graph is acyclic, so every trail ends.
    while let Some(node) = pop_most_probable(&mut frontier, meter)? {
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
                    meter.kernel(crate::certificate::exact_ops::growth(
                        &mut trails,
                        1,
                        meter,
                    ))?;
                    let trail = node
                        .trail
                        .append(&mut trails, copy_edge(edge, system, meter)?);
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
        .map(|trail| path_of(system, root, *trail, &trails, meter))
        .collect::<Result<Vec<_>, _>>()?;
    Ok(ProbabilisticCounterexample {
        item: item.clone(),
        binding: root.over.as_ref().map(|(_, reference)| reference.clone()),
        instance: Some(root.reference.clone()),
        initial: copy_model(&root.start, system, meter)?,
        initial_key: root.walk.root.clone(),
        scheduler: Vec::new(),
        paths,
        subsystem: None,
    })
}

fn path_of(
    system: &ModelSystem<'_>,
    root: &Root,
    trail: Trail,
    trails: &[TrailNode<Edge>],
    meter: &ProbabilityCheck<'_>,
) -> Result<ProbabilityWitnessPath, ProbabilityDocumentError> {
    let mut ordered = Vec::new();
    meter.kernel(crate::certificate::exact_ops::growth(
        &mut ordered,
        trail.len,
        meter,
    ))?;
    let mut cursor = trail.tail;
    while let Some(index) = cursor {
        let node = trails
            .get(index)
            .ok_or(ProbabilityDocumentError::Malformed)?;
        ordered.push(&node.edge);
        cursor = node.parent;
    }
    if ordered.len() != trail.len {
        return Err(ProbabilityDocumentError::Malformed);
    }
    ordered.reverse();
    let steps = ordered
        .into_iter()
        .map(|edge| {
            let post = root
                .walk
                .models
                .get(&edge.to)
                .ok_or(ProbabilityDocumentError::Malformed)?;
            let schedule = crate::Schedule::of(system, &edge.action)
                .map_err(|_| ProbabilityDocumentError::Malformed)?;
            let copy = copy_edge(edge, system, meter)?;
            Ok(ProbabilityWitnessStep {
                choice: crate::ProductAction::Identity(schedule),
                action: Some(copy.action),
                transition: Some(copy.transition),
                draw: Some(copy.draw),
                post: copy_model(post, system, meter)?,
                post_key: copy.to,
                resolved: None,
                elapsed: meter.integer(0)?,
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
pub(crate) fn replay_on_each_witness(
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
#[implements("FR-203-AC-32", "FR-875-AC-4", "FR-875-AC-9", "FR-875-AC-10")]
#[allow(clippy::too_many_arguments)]
pub(crate) fn replay_on_each_witness_with_work_scope(
    system: &ModelSystem<'_>,
    claims: &[CheckedProbabilisticClaim],
    item: &ObligationIdentity,
    evidence: &ProbabilisticCounterexample,
    limits: ProbabilityDocumentLimits,
    max_paths: u64,
    cancel: &Cancel,
    work: Option<&ProbabilityCheck<'_>>,
) -> Result<ProbabilityWitnessReplay, ProbabilityDocumentError> {
    let own_bounds = ProbabilityBounds::new(&limits, cancel);
    ProbabilityCheck::within(work, &own_bounds, |meter| {
        let claim = bind_claim(claims, item, cancel)?;
        if claim.activation().is_each()
            && super::timed::is_window_claim(claim)
            && evidence.instance.is_some()
            && evidence.subsystem.is_some()
        {
            return replay_on_each_window_subsystem(
                system,
                claims,
                claim,
                item,
                evidence,
                limits,
                cancel,
                Some(meter),
            );
        }
        let subject = subject(system, claims, item, cancel, meter)?;
        if &evidence.item != item {
            return Ok(ProbabilityWitnessReplay::Parity);
        }
        let Some(named) = &evidence.instance else {
            return Ok(ProbabilityWitnessReplay::Parity);
        };
        if u64::try_from(evidence.paths.len()).unwrap_or(u64::MAX) > max_paths {
            return Err(paths_limit(max_paths));
        }
        let found = match roots(system, &subject, limits, cancel, meter)? {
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
        }) else {
            return Ok(ProbabilityWitnessReplay::Parity);
        };
        if model_bytes(system, &root.start, meter)?
            != model_bytes(system, &evidence.initial, meter)?
        {
            return Ok(ProbabilityWitnessReplay::Parity);
        }
        if evidence.subsystem.is_some() {
            return replay_on_each_optimum_subsystem(
                system,
                claims,
                item,
                evidence,
                root,
                limits,
                cancel,
                Some(meter),
            );
        }
        let mut arith = Arith {
            meter,
            cancel,
            limits,
        };
        let rebuilt = rebuilt::build(system, &subject, limits, cancel, meter)?;
        let mut violating = meter.integer(0)?;
        let mut not_activated = meter.integer(0)?;
        let mut trails: BTreeSet<Vec<(Key, usize)>> = BTreeSet::new();
        for path in &evidence.paths {
            poll(cancel)?;
            let mut at = &root.walk.root;
            let mut probability = meter.integer(1)?;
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
                        && step.elapsed.is_zero()
                }) else {
                    return Ok(ProbabilityWitnessReplay::Parity);
                };
                let named_state = model_bytes(system, &step.post, meter)?;
                let walked = match root.walk.models.get(&edge.to) {
                    Some(model) => model_bytes(system, model, meter)?,
                    None => None,
                };
                if !matches!((named_state, walked), (Some(left), Some(right)) if left == right) {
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
            ReproducedProbabilityWitness::reproduced(
                super::super::witness::copy_evidence(evidence, system, meter)?,
                violating,
            ),
        )))
    })
}

#[allow(clippy::too_many_arguments)]
#[implements("FR-875-AC-4")]
fn replay_on_each_optimum_subsystem(
    system: &ModelSystem<'_>,
    claims: &[CheckedProbabilisticClaim],
    item: &ObligationIdentity,
    evidence: &ProbabilisticCounterexample,
    root: &Root,
    limits: ProbabilityDocumentLimits,
    cancel: &Cancel,
    work: Option<&ProbabilityCheck<'_>>,
) -> Result<ProbabilityWitnessReplay, ProbabilityDocumentError> {
    if !evidence.paths.is_empty() || !evidence.scheduler.is_empty() {
        return Ok(ProbabilityWitnessReplay::Parity);
    }
    let Some(subsystem) = &evidence.subsystem else {
        return Ok(ProbabilityWitnessReplay::Parity);
    };
    let checked = check_in_role(
        system,
        claims,
        item,
        subsystem.as_bytes(),
        limits,
        cancel,
        work.into(),
        OnEachDocumentRole::Refutation,
    )?;
    let ExactProbabilityCertificateCheck::Accepted(accepted) = checked else {
        return Ok(ProbabilityWitnessReplay::Parity);
    };
    let (Some(values), Some(bindings), Some(instances)) = (
        accepted.initial_values(),
        accepted.initial_bindings(),
        accepted.initial_instances(),
    ) else {
        return Err(ProbabilityDocumentError::Malformed);
    };
    let value = values.iter().zip(bindings).zip(instances).find_map(
        |(((initial, value), binding), instance)| {
            (usize::try_from(*initial).ok() == Some(root.initial_index)
                && *binding == evidence.binding
                && *instance == evidence.instance)
                .then_some(value.as_ref())
                .flatten()
        },
    );
    let Some(value) = value else {
        return Ok(ProbabilityWitnessReplay::Parity);
    };
    let own_bounds = ProbabilityBounds::new(&limits, cancel);
    ProbabilityCheck::within(work, &own_bounds, |meter| {
        let subject = subject(system, claims, item, cancel, meter)?;
        if meets(subject.bound, value, meter)? {
            return Ok(ProbabilityWitnessReplay::Parity);
        }
        Ok(ProbabilityWitnessReplay::Reproduced(Box::new(
            ReproducedProbabilityWitness::reproduced(
                super::super::witness::copy_evidence(evidence, system, meter)?,
                meter.integer(1)?,
            ),
        )))
    })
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
    work: Option<&ProbabilityCheck<'_>>,
) -> Result<ProbabilityWitnessReplay, ProbabilityDocumentError> {
    let own_bounds = ProbabilityBounds::new(&limits, cancel);
    ProbabilityCheck::within(work, &own_bounds, |meter| {
        let subject = subject(system, claims, item, cancel, meter)?;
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
        let instances = Instances::of(system, subject.claim, meter)?;
        if !instances
            .each
            .iter()
            .any(|(_, reference)| reference == named)
        {
            return Ok(ProbabilityWitnessReplay::Parity);
        }
        let over = match (&subject.claim.over(), &evidence.binding) {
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
        let initial = system
            .try_initial(&mut meter.ctx_mut())
            .map_err(|stop| super::timed::expansion_stop(meter, stop))?;
        let named_initial = model_bytes(system, &evidence.initial, meter)?;
        let mut start = None;
        for state in &initial {
            if model_bytes(system, state, meter)? == named_initial {
                start = Some(state);
                break;
            }
        }
        let Some(start) = start else {
            return Ok(ProbabilityWitnessReplay::Parity);
        };
        if start.anchor() != evidence.initial.anchor()
            || start.reached_by() != evidence.initial.reached_by()
        {
            return Ok(ProbabilityWitnessReplay::Parity);
        }
        let mut spent = Spent::default();
        spent.state(&evidence.initial_key, limits)?;
        meter.visit()?;
        let mut state = copy_model(start, system, meter)?;
        let mut active = false;
        let instance = named;
        let binding = (over, instance);
        for position in 0..=path.steps.len() {
            poll(cancel)?;
            if !active {
                if let Some(guard) = &subject.guard {
                    match holds(system, &state, *guard, binding.0, binding.1, cancel, meter) {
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
                                meter,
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
                Checking { cancel, meter },
            )?;
            if position == 0 && current_key != evidence.initial_key {
                return Ok(ProbabilityWitnessReplay::Parity);
            }
            if active {
                match holds(
                    system,
                    &state,
                    subject.target,
                    binding.0,
                    binding.1,
                    cancel,
                    meter,
                ) {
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
                            meter,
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
            meter.visit()?;
            meter.visit()?;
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
            let available = moves(system, &state, subject.workload, cancel, meter)?;
            let named_post = model_bytes(system, &step.post, meter)?;
            let mut found = None;
            for candidate in &available {
                let Some(draw) = step.draw.as_ref() else {
                    break;
                };
                if !candidate.probability.is_zero()
                    && candidate.identity.as_ref() == step.action.as_ref()
                    && matches!((&candidate.transition, &step.transition),
                    (TransitionId::Operation(left), Some(right)) if left == right)
                    && fsl_eval::simulation::model::same_values(&candidate.random, draw)
                    && model_bytes(system, &candidate.post, meter)? == named_post
                {
                    found = Some(candidate);
                    break;
                }
            }
            let Some(found) = found else {
                return Ok(ProbabilityWitnessReplay::Parity);
            };
            let next_active = if active {
                true
            } else {
                match &subject.guard {
                    Some(guard) => {
                        match holds(
                            system,
                            &found.post,
                            *guard,
                            binding.0,
                            binding.1,
                            cancel,
                            meter,
                        ) {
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
                Checking { cancel, meter },
            )?;
            if expected_key != step.post_key {
                return Ok(ProbabilityWitnessReplay::Parity);
            }
            state = copy_model(&found.post, system, meter)?;
            active = next_active;
        }
        Ok(ProbabilityWitnessReplay::Parity)
    })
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
    meter: &ProbabilityCheck<'_>,
) -> Result<ProbabilityWitnessReplay, ProbabilityDocumentError> {
    if position != evidence.paths.first().map_or(0, |path| path.steps.len()) {
        return Ok(ProbabilityWitnessReplay::Parity);
    }
    let state_key = system
        .state_key(
            state,
            filament_semantic_value::identity_limits::IdentityLimits::default(),
            &meter.ctx(),
        )
        .map_err(|error| state_key_error(error, meter))?
        .1;
    let product_state = phase_key(
        system,
        binding.0,
        binding.1,
        state,
        phase_of(active),
        limits,
        Checking { cancel, meter },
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
        ReproducedProbabilityWitness::reproduced_undefined(
            super::super::witness::copy_evidence(evidence, system, meter)?,
            super::super::witness::copy_undefined(witness, system, meter)?,
        ),
    )))
}

pub(super) fn admit_on_each_window_subsystem(
    bytes: &[u8],
    limits: ProbabilityDocumentLimits,
    cancel: &Cancel,
) -> Result<(), ProbabilityDocumentError> {
    let own_bounds = ProbabilityBounds::new(&limits, cancel);
    let own_check = ProbabilityCheck::start(&own_bounds);
    let meter = &own_check;
    decode_timed_windows(bytes, limits, cancel, meter).map(|_| ())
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
    work: Option<&ProbabilityCheck<'_>>,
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
    let own_bounds = ProbabilityBounds::new(&limits, cancel);
    ProbabilityCheck::within(work, &own_bounds, |meter| {
        let (identity, roots) = decode_timed_windows(subsystem.as_bytes(), limits, cancel, meter)?;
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
        let timed = fsl_eval::simulation::model::TimedSystem::new(
            system,
            &claim.subject().alias,
            &meter.ctx(),
        )
        .map_err(|refusal| {
            super::refutation::timed_refusal(refusal, meter)
                .map_or_else(|error| error, |_| ProbabilityDocumentError::Unsupported)
        })?;
        let initials = timed
            .initial(&meter.ctx())
            .map_err(|stop| super::timed::expansion_stop(meter, stop))?;
        let Some(initial) = initials.get(root.initial_index as usize) else {
            return Ok(Replay::Parity);
        };
        let named_initial = model_bytes(system, &evidence.initial, meter)?;
        let expected_initial = model_bytes(system, initial.discrete(), meter)?;
        if !matches!((named_initial, expected_initial), (Some(named), Some(expected)) if named == expected)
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
            Some(meter).into(),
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
        let bound = match &claim.form() {
            ProbForm::Probability { bound, .. } | ProbForm::MeanOfFraction { bound, .. } => bound,
            _ => return Err(ProbabilityDocumentError::Unsupported),
        };
        let violates = match bound {
            Bound::AtLeast(threshold) => meter.lt(value, threshold)?,
            Bound::AtMost(threshold) => meter.gt(value, threshold)?,
        };
        if !violates {
            return Ok(Replay::Parity);
        }
        Ok(Replay::Reproduced(Box::new(
            ReproducedProbabilityWitness::reproduced(
                super::super::witness::copy_evidence(evidence, system, meter)?,
                meter.integer(1)?,
            ),
        )))
    })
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
    #[serde(default, skip_serializing_if = "Option::is_none")]
    policy: Option<Vec<WirePolicy>>,
}
#[derive(Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
struct WirePolicy {
    state: String,
    choice: Box<serde_json::value::RawValue>,
}
#[derive(Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
struct WireConditional {
    mode: String,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    numerator: Option<WirePart>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    denominator: Option<WirePart>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    post: Option<WirePart>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    reset: Option<WirePart>,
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

struct Events<'a, 'c> {
    meter: &'a ProbabilityCheck<'c>,
    stopped: &'a RefCell<Option<ProbabilityDocumentError>>,
    identity: &'a ObligationIdentity,
    /// The `ratio` parts, or `None` for the `vacuous` mode.
    parts: Option<Parts<'a>>,
    optimization: &'a str,
}

impl Events<'_, '_> {
    fn head<S: filament_canonical::Sink + ?Sized>(
        &self,
        kind: &str,
        writer: &mut filament_canonical::Writer<'_, S>,
    ) -> Result<(), filament_canonical::Error> {
        writer.name("identity")?;
        writer.begin_object()?;
        writer.name("model")?;
        match self.identity.model() {
            Some(model) => writer.string(model.as_str())?,
            None => writer.null()?,
        }
        writer.name("node_id")?;
        fsl_foundation::node_wire::encode_node_key(self.identity.node(), writer)?;
        writer.name("ordinal")?;
        writer.integer(i128::from(self.identity.ordinal()))?;
        writer.end_object()?;
        writer.name("kind")?;
        writer.string(kind)?;
        writer.name("objective")?;
        writer.begin_object()?;
        writer.name("optimization")?;
        writer.string(self.optimization)?;
        writer.name("profile")?;
        writer.string(PROFILE)?;
        writer.end_object()
    }

    fn part<S: filament_canonical::Sink + ?Sized>(
        &self,
        kind: &str,
        rows: &[ExactProbabilityValue],
        ranking: &[(Key, u64)],
        policy: Option<&[(Key, serde_json::Value)]>,
        writer: &mut filament_canonical::Writer<'_, S>,
    ) -> Result<(), filament_canonical::Error> {
        writer.begin_object()?;
        self.head(kind, writer)?;
        if let Some(policy) = policy {
            writer.name("policy")?;
            writer.begin_array()?;
            for (state, choice) in policy {
                writer.begin_object()?;
                writer.name("choice")?;
                choice.encode_into(writer)?;
                writer.name("state")?;
                writer.string(&URL_SAFE_NO_PAD.encode(state.as_bytes()))?;
                writer.end_object()?;
            }
            writer.end_array()?;
        }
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
        writer.name("values")?;
        writer.begin_array()?;
        for row in rows {
            writer.begin_object()?;
            writer.name("state")?;
            writer.string(&URL_SAFE_NO_PAD.encode(row.state.as_bytes()))?;
            writer.name("value")?;
            writer.begin_object()?;
            writer.name("denominator")?;
            writer.string(&decimal(row.value.denominator(), self.meter, self.stopped)?)?;
            writer.name("numerator")?;
            writer.string(&decimal(row.value.numerator(), self.meter, self.stopped)?)?;
            writer.end_object()?;
            writer.end_object()?;
        }
        writer.end_array()?;
        writer.end_object()
    }
}

impl filament_canonical::Encode for Events<'_, '_> {
    fn encode_into<S: filament_canonical::Sink + ?Sized>(
        &self,
        writer: &mut filament_canonical::Writer<'_, S>,
    ) -> Result<(), filament_canonical::Error> {
        // RFC 8785 member order: `conditional` precedes `identity`.
        writer.begin_object()?;
        writer.name("conditional")?;
        writer.begin_object()?;
        match &self.parts {
            Some(parts) => {
                writer.name("denominator")?;
                self.part("exact", parts.denominator, parts.ranking, None, writer)?;
                writer.name("mode")?;
                writer.string("ratio")?;
                writer.name("numerator")?;
                self.part("exact", parts.numerator, parts.ranking, None, writer)?;
            }
            None => {
                writer.name("mode")?;
                writer.string("vacuous")?;
            }
        }
        writer.end_object()?;
        self.head("conditional", writer)?;
        if self.parts.is_none() {
            writer.name("values")?;
            writer.begin_array()?;
            writer.end_array()?;
        }
        writer.end_object()
    }
}

/// The decimal text of `value` under the check's bounds. A stop is kept in
/// `stopped` for the caller and ends the encoding.
fn decimal(
    value: &Integer,
    meter: &ProbabilityCheck<'_>,
    stopped: &RefCell<Option<ProbabilityDocumentError>>,
) -> Result<String, filament_canonical::Error> {
    meter
        .integer_text(value)
        .map(|text| text.as_str().to_owned())
        .map_err(|error| {
            *stopped.borrow_mut() = Some(error);
            filament_canonical::Error::ReservationDenied { requested: 0 }
        })
}

fn encode(
    identity: &ObligationIdentity,
    parts: Option<Parts<'_>>,
    limits: ProbabilityDocumentLimits,
    cancel: &Cancel,
    meter: &ProbabilityCheck<'_>,
) -> Result<Vec<u8>, ProbabilityDocumentError> {
    let admission = RefCell::new(writer::Admission::with_used(
        limits.storage_bytes,
        cancel,
        0,
    ));
    let stopped = RefCell::new(None);
    let events = Events {
        meter,
        stopped: &stopped,
        identity,
        parts,
        optimization: "workload",
    };
    let result = writer::encode_reserved(&events, limits.bytes, &admission);
    if let Some(error) = stopped.take() {
        return Err(error);
    }
    if let Some(error) = admission.borrow_mut().take_stop() {
        return Err(error);
    }
    result
}

struct OptimumEvents<'a, 'c> {
    meter: &'a ProbabilityCheck<'c>,
    stopped: &'a RefCell<Option<ProbabilityDocumentError>>,
    identity: &'a ObligationIdentity,
    optimization: &'a str,
    post: &'a [ExactProbabilityValue],
    post_ranks: &'a [(Key, u64)],
    reset: &'a [ExactProbabilityValue],
    reset_ranks: &'a [(Key, u64)],
    reset_policy: &'a [(Key, serde_json::Value)],
}

impl OptimumEvents<'_, '_> {
    fn head<S: filament_canonical::Sink + ?Sized>(
        &self,
        kind: &str,
        writer: &mut filament_canonical::Writer<'_, S>,
    ) -> Result<(), filament_canonical::Error> {
        writer.name("identity")?;
        writer.begin_object()?;
        writer.name("model")?;
        match self.identity.model() {
            Some(model) => writer.string(model.as_str())?,
            None => writer.null()?,
        }
        writer.name("node_id")?;
        fsl_foundation::node_wire::encode_node_key(self.identity.node(), writer)?;
        writer.name("ordinal")?;
        writer.integer(i128::from(self.identity.ordinal()))?;
        writer.end_object()?;
        writer.name("kind")?;
        writer.string(kind)?;
        writer.name("objective")?;
        writer.begin_object()?;
        writer.name("optimization")?;
        writer.string(self.optimization)?;
        writer.name("profile")?;
        writer.string(PROFILE)?;
        writer.end_object()
    }

    fn part<S: filament_canonical::Sink + ?Sized>(
        &self,
        kind: &str,
        rows: &[ExactProbabilityValue],
        ranking: &[(Key, u64)],
        policy: Option<&[(Key, serde_json::Value)]>,
        writer: &mut filament_canonical::Writer<'_, S>,
    ) -> Result<(), filament_canonical::Error> {
        writer.begin_object()?;
        self.head(kind, writer)?;
        if let Some(policy) = policy {
            writer.name("policy")?;
            writer.begin_array()?;
            for (state, choice) in policy {
                writer.begin_object()?;
                writer.name("choice")?;
                choice.encode_into(writer)?;
                writer.name("state")?;
                writer.string(&URL_SAFE_NO_PAD.encode(state.as_bytes()))?;
                writer.end_object()?;
            }
            writer.end_array()?;
        }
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
        writer.name("values")?;
        writer.begin_array()?;
        for row in rows {
            writer.begin_object()?;
            writer.name("state")?;
            writer.string(&URL_SAFE_NO_PAD.encode(row.state.as_bytes()))?;
            writer.name("value")?;
            writer.begin_object()?;
            writer.name("denominator")?;
            writer.string(&decimal(row.value.denominator(), self.meter, self.stopped)?)?;
            writer.name("numerator")?;
            writer.string(&decimal(row.value.numerator(), self.meter, self.stopped)?)?;
            writer.end_object()?;
            writer.end_object()?;
        }
        writer.end_array()?;
        writer.end_object()
    }
}

impl filament_canonical::Encode for OptimumEvents<'_, '_> {
    fn encode_into<S: filament_canonical::Sink + ?Sized>(
        &self,
        writer: &mut filament_canonical::Writer<'_, S>,
    ) -> Result<(), filament_canonical::Error> {
        writer.begin_object()?;
        writer.name("conditional")?;
        writer.begin_object()?;
        writer.name("mode")?;
        writer.string("optimum")?;
        writer.name("post")?;
        self.part("exact", self.post, self.post_ranks, None, writer)?;
        writer.name("reset")?;
        let reset_kind = if matches!(self.optimization, "minimum" | "workload-minimum") {
            "lower"
        } else {
            "upper"
        };
        self.part(
            reset_kind,
            self.reset,
            self.reset_ranks,
            Some(self.reset_policy),
            writer,
        )?;
        writer.end_object()?;
        self.head("conditional", writer)?;
        writer.end_object()
    }
}

struct OptimumDocumentRows<'a> {
    identity: &'a ObligationIdentity,
    optimization: &'a str,
    post: &'a [ExactProbabilityValue],
    post_ranks: &'a [(Key, u64)],
    reset: &'a [ExactProbabilityValue],
    reset_ranks: &'a [(Key, u64)],
    reset_policy: &'a [(Key, serde_json::Value)],
}

fn encode_optimum(
    rows: OptimumDocumentRows<'_>,
    limits: ProbabilityDocumentLimits,
    cancel: &Cancel,
    meter: &ProbabilityCheck<'_>,
) -> Result<Vec<u8>, ProbabilityDocumentError> {
    let OptimumDocumentRows {
        identity,
        optimization,
        post,
        post_ranks,
        reset,
        reset_ranks,
        reset_policy,
    } = rows;
    let admission = RefCell::new(writer::Admission::with_used(
        limits.storage_bytes,
        cancel,
        0,
    ));
    let stopped = RefCell::new(None);
    let events = OptimumEvents {
        meter,
        stopped: &stopped,
        identity,
        optimization,
        post,
        post_ranks,
        reset,
        reset_ranks,
        reset_policy,
    };
    let result = writer::encode_reserved(&events, limits.bytes, &admission);
    if let Some(error) = stopped.take() {
        return Err(error);
    }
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
    policy: Vec<(Key, crate::ProductAction)>,
}

enum Mode {
    Ratio {
        numerator: PartRows,
        denominator: PartRows,
    },
    Vacuous,
    Optimum {
        post: PartRows,
        reset: PartRows,
    },
}

struct Decoded {
    identity: ObligationIdentity,
    mode: Mode,
    optimization: ProbabilityObjective,
}

fn identity_of(
    wire: WireIdentity,
    meter: &ProbabilityCheck<'_>,
) -> Result<ObligationIdentity, ProbabilityDocumentError> {
    let node = meter.kernel(fsl_foundation::node_wire::node_key_from_text(
        wire.node_id.get(),
        meter.bounds(),
        meter.storage(),
    ))?;
    Ok(ObligationIdentity::new(
        node,
        wire.model.map(crate::ModelIdentity::new),
        wire.ordinal,
    ))
}

fn member_error(error: ProbabilityDocumentError, member: &'static str) -> ProbabilityDocumentError {
    match error {
        ProbabilityDocumentError::Malformed
        | ProbabilityDocumentError::Noncanonical
        | ProbabilityDocumentError::Unsupported => {
            ProbabilityDocumentError::MalformedMember(member)
        }
        other => other,
    }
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
    let own_bounds = ProbabilityBounds::new(&limits, cancel);
    let own_check = ProbabilityCheck::start(&own_bounds);
    let meter = &own_check;
    decode_timed_windows(bytes, limits, cancel, meter).map(|(identity, _)| identity)
}

fn decode_timed_windows(
    bytes: &[u8],
    limits: ProbabilityDocumentLimits,
    cancel: &Cancel,
    meter: &ProbabilityCheck<'_>,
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
    let identity = identity_of(wire.identity, meter)?;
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
#[implements("FR-201-AC-54")]
#[implements("FR-201-AC-79")]
fn decode(
    bytes: &[u8],
    limits: ProbabilityDocumentLimits,
    cancel: &Cancel,
    meter: &ProbabilityCheck<'_>,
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
        "optimum" => wire.values.is_none(),
        _ => true,
    };
    if !values_fit {
        return Err(ProbabilityDocumentError::MalformedMember("values"));
    }
    let identity = identity_of(wire.identity, meter)?;
    let optimization = wire.objective.optimization.as_str();
    let mode = match conditional.mode.as_str() {
        "ratio" if workload && conditional.post.is_none() && conditional.reset.is_none() => {
            let part = |name: &'static str, part: Option<WirePart>| {
                let part = part.ok_or(ProbabilityDocumentError::MalformedMember(name))?;
                if part.kind != "exact"
                    || part.objective.profile != PROFILE
                    || part.objective.optimization != "workload"
                    || identity_of(part.identity, meter)? != identity
                    || part.policy.is_some()
                {
                    return Err(ProbabilityDocumentError::MalformedMember(name));
                }
                let mut values = Vec::with_capacity(part.values.len());
                for row in part.values {
                    poll(cancel)?;
                    values.push(ExactProbabilityValue {
                        state: decode_key_with(&row.state, limits, true)
                            .map_err(|error| member_error(error, "values"))?,
                        value: ratio(row.value, limits.scalar_bits, meter, cancel)
                            .map_err(|error| member_error(error, "values"))?,
                    });
                }
                ordered(values.iter().map(|row| row.state.clone()))
                    .map_err(|_| ProbabilityDocumentError::MalformedMember(name))?;
                let mut ranks = Vec::with_capacity(part.ranking.len());
                for row in part.ranking {
                    poll(cancel)?;
                    if row.rank > MAX_COUNT {
                        return Err(ProbabilityDocumentError::MalformedMember("ranking"));
                    }
                    ranks.push((
                        decode_key_with(&row.state, limits, true)
                            .map_err(|error| member_error(error, "ranking"))?,
                        row.rank,
                    ));
                }
                ordered(ranks.iter().map(|(state, _)| state.clone()))
                    .map_err(|_| ProbabilityDocumentError::MalformedMember(name))?;
                Ok::<_, ProbabilityDocumentError>(PartRows {
                    values,
                    ranks,
                    policy: Vec::new(),
                })
            };
            let numerator = part("numerator", conditional.numerator)?;
            let denominator = part("denominator", conditional.denominator)?;
            Mode::Ratio {
                numerator,
                denominator,
            }
        }
        "vacuous"
            if workload
                && conditional.numerator.is_none()
                && conditional.denominator.is_none()
                && conditional.post.is_none()
                && conditional.reset.is_none() =>
        {
            Mode::Vacuous
        }
        "optimum"
            if matches!(
                optimization,
                "minimum" | "maximum" | "workload-minimum" | "workload-maximum"
            ) && conditional.numerator.is_none()
                && conditional.denominator.is_none() =>
        {
            let decode_part = |name: &'static str,
                               part: Option<WirePart>,
                               expected_kind: &'static str|
             -> Result<PartRows, ProbabilityDocumentError> {
                let part = part.ok_or(ProbabilityDocumentError::MalformedMember(name))?;
                if part.kind != expected_kind
                    || part.objective.profile != PROFILE
                    || part.objective.optimization != optimization
                    || identity_of(part.identity, meter)? != identity
                    || (expected_kind == "exact" && part.policy.is_some())
                    || (expected_kind != "exact" && part.policy.is_none())
                {
                    return Err(ProbabilityDocumentError::MalformedMember(name));
                }
                let mut values = Vec::with_capacity(part.values.len());
                for row in part.values {
                    poll(cancel)?;
                    values.push(ExactProbabilityValue {
                        state: decode_key_with(&row.state, limits, true)
                            .map_err(|error| member_error(error, "values"))?,
                        value: ratio(row.value, limits.scalar_bits, meter, cancel)
                            .map_err(|error| member_error(error, "values"))?,
                    });
                }
                ordered(values.iter().map(|row| row.state.clone()))
                    .map_err(|_| ProbabilityDocumentError::MalformedMember("values"))?;
                let mut ranks = Vec::with_capacity(part.ranking.len());
                for row in part.ranking {
                    poll(cancel)?;
                    if row.rank > MAX_COUNT {
                        return Err(ProbabilityDocumentError::MalformedMember("ranking"));
                    }
                    ranks.push((
                        decode_key_with(&row.state, limits, true)
                            .map_err(|error| member_error(error, "ranking"))?,
                        row.rank,
                    ));
                }
                ordered(ranks.iter().map(|(state, _)| state.clone()))
                    .map_err(|_| ProbabilityDocumentError::MalformedMember("ranking"))?;
                let mut policy = Vec::new();
                for row in part.policy.unwrap_or_default() {
                    poll(cancel)?;
                    let state = decode_key_with(&row.state, limits, true)
                        .map_err(|error| member_error(error, "policy"))?;
                    let choice = reset_policy_action(row.choice.get())?;
                    policy.push((state, choice));
                }
                ordered(policy.iter().map(|(state, _)| state.clone()))
                    .map_err(|_| ProbabilityDocumentError::MalformedMember("policy"))?;
                Ok(PartRows {
                    values,
                    ranks,
                    policy,
                })
            };
            let post = decode_part("post", conditional.post, "exact")?;
            let reset_kind = if matches!(optimization, "minimum" | "workload-minimum") {
                "lower"
            } else {
                "upper"
            };
            let reset = decode_part("reset", conditional.reset, reset_kind)?;
            Mode::Optimum { post, reset }
        }
        _ => return Err(ProbabilityDocumentError::MalformedMember("mode")),
    };
    let optimization = match optimization {
        "workload" => ProbabilityObjective::Workload,
        "minimum" => ProbabilityObjective::Minimum,
        "maximum" => ProbabilityObjective::Maximum,
        "workload-minimum" => ProbabilityObjective::WorkloadMinimum,
        "workload-maximum" => ProbabilityObjective::WorkloadMaximum,
        _ => return Err(ProbabilityDocumentError::OptimizationMismatch),
    };
    Ok(Decoded {
        identity,
        mode,
        optimization,
    })
}

/// The canonical `[operation,receiver,arguments]` octets of a scheduled
/// identity, from the identity's own canonical transition key. The reset
/// policy compares and writes these octets; it never derives a `Schedule`.
fn reset_identity_triple(
    system: &ModelSystem<'_>,
    identity: &ScheduledIdentity,
) -> Result<Vec<u8>, ProbabilityDocumentError> {
    struct Triple<'d>([filament_canonical::NodeRef<'d>; 3]);
    impl Encode for Triple<'_> {
        fn encode_into<S: filament_canonical::Sink + ?Sized>(
            &self,
            writer: &mut filament_canonical::Writer<'_, S>,
        ) -> Result<(), filament_canonical::Error> {
            writer.begin_array()?;
            for node in &self.0 {
                node.encode_into(writer)?;
            }
            writer.end_array()
        }
    }
    let malformed = || ProbabilityDocumentError::Malformed;
    let key = system
        .scheduled_identity_key(identity)
        .map_err(|_| malformed())?;
    let read =
        |bytes: &[u8]| filament_canonical::read(bytes, u64::try_from(bytes.len()).ok()?).ok();
    let transition = read(&key).ok_or_else(malformed)?;
    let filament_canonical::Node::Object(members) = transition.root().node() else {
        return Err(malformed());
    };
    let (mut operation, mut receiver, mut arguments) = (None, None, None);
    for (name, member) in members {
        match name {
            "operation" => operation = Some(member),
            "receiver" => receiver = Some(member),
            "arguments" => arguments = Some(member),
            _ => {}
        }
    }
    let (Some(operation), Some(receiver), Some(arguments)) = (operation, receiver, arguments)
    else {
        return Err(malformed());
    };
    let filament_canonical::Node::String(operation) = operation.node() else {
        return Err(malformed());
    };
    let operation = read(operation.as_bytes()).ok_or_else(malformed)?;
    filament_canonical::to_vec(
        &Triple([operation.root(), receiver, arguments]),
        filament_canonical::Limits::new(u64::MAX),
    )
    .map_err(|_| malformed())
}

/// Admit the reset policy's two action forms, retaining the native action.
/// A Schedule is supplied syntax here; enabledness is checked against the
/// independently reconstructed choices in `check_optimum_document`.
#[ix_trace_rs::string_edge]
#[implements("FR-201-AC-54")]
fn reset_policy_action(text: &str) -> Result<crate::ProductAction, ProbabilityDocumentError> {
    let malformed = || ProbabilityDocumentError::MalformedMember("policy");
    let value: serde_json::Value = serde_json::from_str(text).map_err(|_| malformed())?;
    let Some(parts) = value.as_array() else {
        return Err(malformed());
    };
    match parts.as_slice() {
        [tag] if tag.as_str() == Some("reset") => Ok(crate::ProductAction::Reset),
        [tag, schedule] if tag.as_str() == Some("identity") => {
            let bytes = serde_json::to_vec(schedule).map_err(|_| malformed())?;
            crate::Schedule::read_canonical(&bytes)
                .map(crate::ProductAction::Identity)
                .map_err(|_| malformed())
        }
        _ => Err(malformed()),
    }
}

pub(super) fn identity(
    bytes: &[u8],
    limits: ProbabilityDocumentLimits,
    cancel: &Cancel,
) -> Result<ObligationIdentity, ProbabilityDocumentError> {
    let own_bounds = ProbabilityBounds::new(&limits, cancel);
    let own_check = ProbabilityCheck::start(&own_bounds);
    let meter = &own_check;
    Ok(decode(bytes, limits, cancel, meter)?.identity)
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
        pub(super) choices: Vec<Vec<(Key, Rational)>>,
        pub(super) choice_ids: Vec<Option<ScheduledIdentity>>,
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
        meter: &ProbabilityCheck<'_>,
    ) -> Result<Graph, ProbabilityDocumentError> {
        build_with_root_index(system, subject, limits, cancel, meter, false)
    }

    pub(super) fn build_with_root_index(
        system: &ModelSystem<'_>,
        subject: &Subject<'_>,
        limits: ProbabilityDocumentLimits,
        cancel: &Cancel,
        meter: &ProbabilityCheck<'_>,
        root_indexed: bool,
    ) -> Result<Graph, ProbabilityDocumentError> {
        #[cfg(feature = "test-support")]
        crate::measurement_support::observe_probability_graph_build();
        let claim = subject.claim;
        let overs: Vec<Option<(ModelInstance, ObjectReference)>> = match &claim.over() {
            None => vec![None],
            Some(over) => instances_of(system, over.1, meter)?
                .into_iter()
                .map(Some)
                .collect(),
        };
        let instances = instances_of(system, subject.instance_type, meter)?;
        let mut spent = Spent::default();
        let mut graph = Graph {
            nodes: BTreeMap::new(),
            roots: Vec::new(),
        };
        for (position, start) in canonical_initials(system, limits, cancel, meter)?
            .into_iter()
            .enumerate()
        {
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
                        root_indexed.then_some(initial as usize),
                        cancel,
                        meter,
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
        root_index: Option<usize>,
        cancel: &Cancel,
        meter: &ProbabilityCheck<'_>,
    ) -> Result<Key, ProbabilityDocumentError> {
        let guard_holds = |state: &ModelSimState| match &subject.guard {
            Some(guard) => holds(system, state, *guard, over, instance, cancel, meter),
            None => Ok(true),
        };
        let first = guard_holds(start)?;
        let root = phase_key_with_root(
            PhaseKeyContext {
                system,
                over,
                instance,
                state: start,
                phase: phase_of(first),
                root: root_index,
            },
            limits,
            cancel,
            meter,
            &mut spent.storage,
        )?;
        let mut visited: BTreeSet<Key> = BTreeSet::from([root.clone()]);
        spent.state(&root, limits)?;
        let mut stack = vec![(root.clone(), start.clone(), first)];
        while let Some((key, state, active)) = stack.pop() {
            poll(cancel)?;
            if nodes.contains_key(&key) {
                continue;
            }
            if active
                && holds(
                    system,
                    &state,
                    subject.target,
                    over,
                    instance,
                    cancel,
                    meter,
                )?
            {
                nodes.insert(
                    key,
                    Node {
                        active,
                        leaf: Some(true),
                        next: Vec::new(),
                        choices: Vec::new(),
                        choice_ids: Vec::new(),
                    },
                );
                continue;
            }
            let steps = moves(system, &state, subject.workload, cancel, meter)?;
            let mut next = Vec::with_capacity(steps.len());
            let mut choices: Vec<ScheduledChoice> = Vec::new();
            for step in steps {
                poll(cancel)?;
                let next_active = active || guard_holds(&step.post)?;
                let to = phase_key_with_root(
                    PhaseKeyContext {
                        system,
                        over,
                        instance,
                        state: &step.post,
                        phase: phase_of(next_active),
                        root: root_index,
                    },
                    limits,
                    cancel,
                    meter,
                    &mut spent.storage,
                )?;
                spent.edge(limits)?;
                if visited.insert(to.clone()) {
                    spent.state(&to, limits)?;
                    stack.push((to.clone(), step.post, next_active));
                }
                next.push((to.clone(), meter.copy(&step.probability)?));
                let action = if subject.workload.is_some() {
                    None
                } else {
                    step.identity
                };
                let choice = choices.iter_mut().find(|(known, _)| *known == action);
                if let Some((_, edges)) = choice {
                    edges.push((to.clone(), step.probability));
                } else {
                    choices.push((action, vec![(to, step.probability)]));
                }
            }
            let leaf = next.is_empty().then_some(false);
            let (choice_ids, choice_rows): (Vec<_>, Vec<_>) = choices.into_iter().unzip();
            nodes.insert(
                key,
                Node {
                    active,
                    leaf,
                    next,
                    choice_ids,
                    choices: choice_rows,
                },
            );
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

fn check_cyclic_post_values(
    graph: &rebuilt::Graph,
    values: &BTreeMap<Key, Rational>,
    minimum: bool,
    meter: &ProbabilityCheck<'_>,
    cancel: &Cancel,
) -> Result<Option<ProbabilityCertificateRejection>, ProbabilityDocumentError> {
    let active = graph
        .nodes
        .iter()
        .filter_map(|(key, node)| node.active.then_some(key.clone()))
        .collect::<BTreeSet<_>>();
    let mut targets = BTreeSet::new();
    for key in &active {
        poll(cancel)?;
        charge_post_check(meter)?;
        if graph
            .nodes
            .get(key)
            .is_some_and(|node| node.leaf == Some(true))
        {
            targets.insert(key.clone());
        }
    }
    let mut zero = BTreeSet::new();
    if minimum {
        zero.extend(active.difference(&targets).cloned());
        loop {
            poll(cancel)?;
            let mut removed = Vec::new();
            for key in &zero {
                poll(cancel)?;
                charge_post_check(meter)?;
                let node = graph
                    .nodes
                    .get(key)
                    .ok_or(ProbabilityDocumentError::Malformed)?;
                if node.leaf == Some(false) {
                    continue;
                }
                let remains_zero = node.choices.iter().any(|choice| {
                    choice
                        .iter()
                        .all(|(to, probability)| probability.is_zero() || zero.contains(to))
                });
                if !remains_zero {
                    removed.push(key.clone());
                }
            }
            if removed.is_empty() {
                break;
            }
            for key in removed {
                zero.remove(&key);
            }
        }
    } else {
        let mut can_reach = targets.clone();
        loop {
            poll(cancel)?;
            let mut added = Vec::new();
            for key in &active {
                poll(cancel)?;
                charge_post_check(meter)?;
                if can_reach.contains(key) {
                    continue;
                }
                let node = graph
                    .nodes
                    .get(key)
                    .ok_or(ProbabilityDocumentError::Malformed)?;
                if node.choices.iter().any(|choice| {
                    choice
                        .iter()
                        .any(|(to, probability)| !probability.is_zero() && can_reach.contains(to))
                }) {
                    added.push(key.clone());
                }
            }
            if added.is_empty() {
                break;
            }
            can_reach.extend(added);
        }
        zero.extend(active.difference(&can_reach).cloned());
    }
    for key in &active {
        poll(cancel)?;
        charge_post_check(meter)?;
        let value = values.get(key).ok_or(ProbabilityDocumentError::Malformed)?;
        let node = graph
            .nodes
            .get(key)
            .ok_or(ProbabilityDocumentError::Malformed)?;
        let valid = if node.leaf == Some(true) {
            *value == meter.integer(1)?
        } else if zero.contains(key) {
            value.is_zero()
        } else {
            !value.is_zero()
        };
        if !valid {
            return Ok(Some(ProbabilityCertificateRejection {
                rule: ProbabilityCertificateRule::InequalityFails,
                at: ProbabilityCertificateLocus::ProductPart {
                    key: key.clone(),
                    part: ProbabilityCertificatePart::Post,
                },
            }));
        }
    }
    Ok(None)
}

fn charge_post_check(meter: &ProbabilityCheck<'_>) -> Result<(), ProbabilityDocumentError> {
    meter.visit_edges(usize::try_from(1_u64).unwrap_or(usize::MAX))
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum OnEachDocumentRole {
    Claim,
    Refutation,
}

#[implements("FR-875-AC-4")]
pub(super) fn admit_on_each_optimum_subsystem(
    bytes: &[u8],
    limits: ProbabilityDocumentLimits,
    cancel: &Cancel,
) -> Result<(), ProbabilityDocumentError> {
    let own_bounds = ProbabilityBounds::new(&limits, cancel);
    let own_check = ProbabilityCheck::start(&own_bounds);
    let meter = &own_check;
    let document = decode(bytes, limits, cancel, meter)?;
    if !matches!(document.mode, Mode::Optimum { .. }) {
        return Err(ProbabilityDocumentError::MalformedMember("mode"));
    }
    Ok(())
}

struct OptimumCheckContext<'a, 's, 'c> {
    system: &'a ModelSystem<'s>,
    subject: &'a Subject<'s>,
    graph: &'a rebuilt::Graph,
    mode: Mode,
    bytes: &'a [u8],
    limits: ProbabilityDocumentLimits,
    cancel: &'a Cancel,
    meter: &'a ProbabilityCheck<'c>,
    role: OnEachDocumentRole,
}

#[implements("FR-201-AC-54", "FR-875-AC-4")]
fn check_optimum_document(
    context: OptimumCheckContext<'_, '_, '_>,
) -> Result<ExactProbabilityCertificateCheck, ProbabilityDocumentError> {
    let OptimumCheckContext {
        system,
        subject,
        graph,
        mode,
        bytes,
        limits,
        cancel,
        meter,
        role,
    } = context;
    let Mode::Optimum { post, reset } = mode else {
        return Err(ProbabilityDocumentError::MalformedMember("mode"));
    };
    let post_values = post
        .values
        .into_iter()
        .map(|row| (row.state, row.value))
        .collect::<BTreeMap<_, _>>();
    let reset_values = reset
        .values
        .into_iter()
        .map(|row| (row.state, row.value))
        .collect::<BTreeMap<_, _>>();
    let post_ranks = post.ranks.iter().cloned().collect::<BTreeMap<_, _>>();
    let reset_ranks = reset.ranks.iter().cloned().collect::<BTreeMap<_, _>>();
    let policy = reset.policy.iter().cloned().collect::<BTreeMap<_, _>>();
    let active = graph
        .nodes
        .iter()
        .filter_map(|(key, node)| node.active.then_some(key.clone()))
        .collect::<BTreeSet<_>>();
    let waiting = graph
        .nodes
        .iter()
        .filter_map(|(key, node)| (!node.active).then_some(key.clone()))
        .collect::<BTreeSet<_>>();
    fn same_keys<T>(rows: &BTreeMap<Key, T>, expected: &BTreeSet<Key>) -> bool {
        rows.len() == expected.len() && rows.keys().eq(expected.iter())
    }
    if !same_keys(&post_values, &active) || !same_keys(&post_ranks, &active) {
        return Ok(reject(
            ProbabilityCertificateRule::Malformed,
            ProbabilityCertificateLocus::Member("post"),
        ));
    }
    if !same_keys(&reset_values, &waiting) {
        return Ok(reject(
            ProbabilityCertificateRule::Malformed,
            ProbabilityCertificateLocus::Member("values"),
        ));
    }
    if !same_keys(&reset_ranks, &waiting) {
        return Ok(reject(
            ProbabilityCertificateRule::Malformed,
            ProbabilityCertificateLocus::Member("ranking"),
        ));
    }
    if !same_keys(&policy, &waiting) {
        return Ok(reject(
            ProbabilityCertificateRule::Malformed,
            ProbabilityCertificateLocus::Member("policy"),
        ));
    }

    let minimum = matches!(subject.bound, Bound::AtLeast(_));
    // The independent cyclic Exact pass rejects arbitrary positive fixed
    // points in active end components before reset values are read.
    if let Some(rejection) = check_cyclic_post_values(graph, &post_values, minimum, meter, cancel)?
    {
        return Ok(ExactProbabilityCertificateCheck::Rejected(rejection));
    }
    let mut arith = Arith {
        meter,
        cancel,
        limits,
    };

    // Re-derive post's Bellman value at every active state, independently of
    // the producer. Active terminal states are fixed by the target predicate.
    for (key, node) in graph.nodes.iter().filter(|(_, node)| node.active) {
        poll(cancel)?;
        let offered = post_values
            .get(key)
            .ok_or(ProbabilityDocumentError::Malformed)?;
        let expected = match node.leaf {
            Some(true) => meter.integer(1)?,
            Some(false) => meter.integer(0)?,
            None => {
                let mut candidates = Vec::new();
                for choice in &node.choices {
                    candidates.push(expectation(choice, &post_values, &mut arith)?);
                }
                choose_extreme(candidates, minimum, meter)?
            }
        };
        if &expected != offered {
            return Ok(reject(
                ProbabilityCertificateRule::InequalityFails,
                ProbabilityCertificateLocus::ProductPart {
                    key: key.clone(),
                    part: ProbabilityCertificatePart::Post,
                },
            ));
        }
    }
    for (key, node) in graph.nodes.iter().filter(|(_, node)| node.active) {
        poll(cancel)?;
        let value = post_values
            .get(key)
            .ok_or(ProbabilityDocumentError::Malformed)?;
        let rank = post_ranks
            .get(key)
            .copied()
            .ok_or(ProbabilityDocumentError::Malformed)?;
        let is_target = node.leaf == Some(true);
        if is_target || value.is_zero() {
            if rank != 0 {
                return Ok(reject(
                    ProbabilityCertificateRule::RankBroken,
                    ProbabilityCertificateLocus::ProductPart {
                        key: key.clone(),
                        part: ProbabilityCertificatePart::Post,
                    },
                ));
            }
            continue;
        }
        if rank == 0 {
            return Ok(reject(
                ProbabilityCertificateRule::RankBroken,
                ProbabilityCertificateLocus::ProductPart {
                    key: key.clone(),
                    part: ProbabilityCertificatePart::Post,
                },
            ));
        }
        let progresses = |choice: &Vec<(Key, Rational)>| {
            choice.iter().any(|(next, probability)| {
                !probability.is_zero()
                    && post_values
                        .get(next)
                        .is_some_and(|next_value| !next_value.is_zero())
                    && post_ranks
                        .get(next)
                        .is_some_and(|next_rank| *next_rank < rank)
            })
        };
        let progress = if minimum {
            !node.choices.is_empty() && node.choices.iter().all(progresses)
        } else {
            let mut found = false;
            for choice in &node.choices {
                if expectation(choice, &post_values, &mut arith)? == *value && progresses(choice) {
                    found = true;
                    break;
                }
            }
            found
        };
        if !progress {
            return Ok(reject(
                ProbabilityCertificateRule::RankBroken,
                ProbabilityCertificateLocus::ProductPart {
                    key: key.clone(),
                    part: ProbabilityCertificatePart::Post,
                },
            ));
        }
    }

    // Assign every reachable waiting key to its independently discovered
    // initial key. The reset action always returns to that key.
    let mut owners: BTreeMap<Key, BTreeSet<Key>> = BTreeMap::new();
    let mut root_actions: RootActions = BTreeMap::new();
    for root in &graph.roots {
        let mut reached = BTreeSet::from([root.key.clone()]);
        let mut stack = vec![root.key.clone()];
        while let Some(key) = stack.pop() {
            poll(cancel)?;
            for (next, _) in graph
                .nodes
                .get(&key)
                .ok_or(ProbabilityDocumentError::Malformed)?
                .next
                .iter()
            {
                if reached.insert(next.clone()) {
                    stack.push(next.clone());
                }
            }
        }
        let partition = reached
            .iter()
            .filter(|key| graph.nodes.get(*key).is_some_and(|node| !node.active))
            .cloned()
            .collect::<BTreeSet<_>>();
        #[cfg(feature = "test-support")]
        crate::measurement_support::observe_probability_partition();
        let mut partition_choices = BTreeMap::new();
        for key in &partition {
            let node = graph
                .nodes
                .get(key)
                .ok_or(ProbabilityDocumentError::Malformed)?;
            let mut choices = Vec::new();
            meter.kernel(crate::certificate::exact_ops::growth(
                &mut choices,
                node.choices.len(),
                meter,
            ))?;
            for choice in &node.choices {
                choices.push(copy_rows(choice, meter)?);
            }
            partition_choices.insert(key.clone(), choices);
        }
        let reset_eligible =
            waiting_end_component_members(&partition, &partition_choices, arith.meter, cancel)?;
        for key in &partition {
            owners
                .entry(key.clone())
                .or_default()
                .insert(root.key.clone());
            let node = graph
                .nodes
                .get(key)
                .ok_or(ProbabilityDocumentError::Malformed)?;
            let actions = if !rebuilt::reaches_activation(graph, key, cancel)? {
                vec![(vec![(root.key.clone(), meter.integer(1)?)], true)]
            } else {
                let mut actions = Vec::new();
                meter.kernel(crate::certificate::exact_ops::growth(
                    &mut actions,
                    node.choices.len() + 1,
                    meter,
                ))?;
                for choice in &node.choices {
                    actions.push((copy_rows(choice, meter)?, false));
                }
                if reset_eligible.contains(key) {
                    actions.push((vec![(root.key.clone(), meter.integer(1)?)], true));
                }
                actions
            };
            root_actions
                .entry(key.clone())
                .or_default()
                .insert(root.key.clone(), actions);
        }
    }

    // Every action, including the synthetic reset at a waiting end component,
    // must respect the proper optimum's submartingale/supermartingale bound.
    for key in &waiting {
        let value = reset_values
            .get(key)
            .ok_or(ProbabilityDocumentError::Malformed)?;
        let owners = owners.get(key).ok_or(ProbabilityDocumentError::Malformed)?;
        for owner in owners {
            let actions = root_actions
                .get(key)
                .and_then(|by_owner| by_owner.get(owner))
                .ok_or(ProbabilityDocumentError::Malformed)?;
            if actions.is_empty() {
                return Err(ProbabilityDocumentError::Malformed);
            }
            for (action, _) in actions {
                let expectation =
                    expectation_lookup(action, &post_values, &reset_values, graph, &mut arith)?;
                let respects = if minimum {
                    meter.le(value, &expectation)?
                } else {
                    meter.le(&expectation, value)?
                };
                if !respects {
                    return Ok(reject(
                        ProbabilityCertificateRule::InequalityFails,
                        ProbabilityCertificateLocus::ProductPart {
                            key: key.clone(),
                            part: ProbabilityCertificatePart::Reset,
                        },
                    ));
                }
            }
        }
    }

    // The selected deterministic policy must satisfy its equations and make
    // progress to an activating terminal copy under the offered rank.
    for key in &waiting {
        let action = policy.get(key).ok_or(ProbabilityDocumentError::Malformed)?;
        let node = graph
            .nodes
            .get(key)
            .ok_or(ProbabilityDocumentError::Malformed)?;
        let selected_choice = match action {
            crate::ProductAction::Reset => None,
            crate::ProductAction::Identity(schedule) => Some(
                node.choice_ids
                    .iter()
                    .enumerate()
                    .find_map(|(index, identity)| {
                        let identity = identity.as_ref()?;
                        let known = reset_identity_triple(system, identity).ok()?;
                        (known == schedule.as_bytes()).then_some(index)
                    })
                    .ok_or(ProbabilityDocumentError::MalformedMember("policy"))?,
            ),
            _ => return Err(ProbabilityDocumentError::MalformedMember("policy")),
        };
        let owners = owners.get(key).ok_or(ProbabilityDocumentError::Malformed)?;
        for owner in owners {
            let actions = root_actions
                .get(key)
                .and_then(|by_owner| by_owner.get(owner))
                .ok_or(ProbabilityDocumentError::Malformed)?;
            let (selected_edges, _) = match selected_choice {
                Some(index) => actions
                    .get(index)
                    .filter(|(_, is_reset)| !is_reset)
                    .ok_or(ProbabilityDocumentError::MalformedMember("policy"))?,
                None => actions
                    .iter()
                    .find(|(_, is_reset)| *is_reset)
                    .ok_or(ProbabilityDocumentError::MalformedMember("policy"))?,
            };
            let expected = expectation_lookup(
                selected_edges,
                &post_values,
                &reset_values,
                graph,
                &mut arith,
            )?;
            if reset_values.get(key) != Some(&expected) {
                return Ok(reject(
                    ProbabilityCertificateRule::InequalityFails,
                    ProbabilityCertificateLocus::ProductPart {
                        key: key.clone(),
                        part: ProbabilityCertificatePart::Reset,
                    },
                ));
            }
            let rank = reset_ranks.get(key).copied().unwrap_or(0);
            let progresses = selected_edges.iter().any(|(to, probability)| {
                !probability.is_zero()
                    && if graph.nodes.get(to).is_some_and(|node| node.active) {
                        0 < rank
                    } else {
                        reset_ranks.get(to).is_some_and(|next| *next < rank)
                    }
            });
            if !progresses {
                return Ok(reject(
                    ProbabilityCertificateRule::RankBroken,
                    ProbabilityCertificateLocus::ProductPart {
                        key: key.clone(),
                        part: ProbabilityCertificatePart::Reset,
                    },
                ));
            }
        }
    }

    let side = match subject.bound {
        Bound::AtLeast(_) => ProbabilityBoundSide::AtLeast,
        Bound::AtMost(_) => ProbabilityBoundSide::AtMost,
    };
    let mut coverage = Vec::new();
    let mut bindings = Vec::new();
    let mut instances = Vec::new();
    let mut least: Option<Rational> = None;
    for root in &graph.roots {
        let node = graph
            .nodes
            .get(&root.key)
            .ok_or(ProbabilityDocumentError::Malformed)?;
        let value = if node.active {
            post_values.get(&root.key)
        } else if rebuilt::reaches_activation(graph, &root.key, cancel)? {
            reset_values.get(&root.key)
        } else {
            continue;
        }
        .ok_or(ProbabilityDocumentError::Malformed)?;
        if role == OnEachDocumentRole::Claim && !meets(subject.bound, value, meter)? {
            return Ok(reject(
                ProbabilityCertificateRule::ThresholdMissed,
                ProbabilityCertificateLocus::ProductPart {
                    key: root.key.clone(),
                    part: ProbabilityCertificatePart::Reset,
                },
            ));
        }
        let replace = match least.as_ref() {
            None => true,
            Some(known) => match subject.bound {
                Bound::AtLeast(_) => meter.lt(value, known)?,
                Bound::AtMost(_) => meter.gt(value, known)?,
            },
        };
        if replace {
            least = Some(meter.copy(value)?);
        }
        coverage.push((root.initial, Some(meter.copy(value)?)));
        bindings.push(root.binding.clone());
        instances.push(root.instance.clone());
    }
    let Some(value) = least else {
        return Err(ProbabilityDocumentError::Malformed);
    };
    Ok(ExactProbabilityCertificateCheck::Accepted(Box::new(
        ExactProbabilityAcceptance {
            initial_values: Some(CheckedInitialValues {
                values: coverage,
                bindings,
                instances: Some(instances),
            }),
            bound: None,
            policy: Vec::new(),
            value,
            side,
            certificate: ExactProbabilityCertificate {
                values: rows_of(&reset_values, meter)?,
            },
            document: meter.copy_document(bytes),
        },
    )))
}

fn expectation(
    edges: &[(Key, Rational)],
    values: &BTreeMap<Key, Rational>,
    arith: &mut Arith<'_, '_>,
) -> Result<Rational, ProbabilityDocumentError> {
    let mut mass = arith.meter.integer(0)?;
    let mut sum = arith.meter.integer(0)?;
    for (key, probability) in edges {
        let value = values.get(key).ok_or(ProbabilityDocumentError::Malformed)?;
        let product = arith.apply(filament_exact::RationalArithmetic::Multiply(
            probability,
            value,
        ))?;
        sum = arith.apply(filament_exact::RationalArithmetic::Add(&sum, &product))?;
        mass = arith.apply(filament_exact::RationalArithmetic::Add(&mass, probability))?;
    }
    if mass != arith.meter.integer(1)? {
        return Err(ProbabilityDocumentError::Malformed);
    }
    Ok(sum)
}

fn expectation_lookup(
    edges: &[(Key, Rational)],
    post: &BTreeMap<Key, Rational>,
    reset: &BTreeMap<Key, Rational>,
    graph: &rebuilt::Graph,
    arith: &mut Arith<'_, '_>,
) -> Result<Rational, ProbabilityDocumentError> {
    let mut mass = arith.meter.integer(0)?;
    let mut sum = arith.meter.integer(0)?;
    for (key, probability) in edges {
        let value = if graph.nodes.get(key).is_some_and(|node| node.active) {
            post.get(key)
        } else {
            reset.get(key)
        }
        .ok_or(ProbabilityDocumentError::Malformed)?;
        let product = arith.apply(filament_exact::RationalArithmetic::Multiply(
            probability,
            value,
        ))?;
        sum = arith.apply(filament_exact::RationalArithmetic::Add(&sum, &product))?;
        mass = arith.apply(filament_exact::RationalArithmetic::Add(&mass, probability))?;
    }
    if mass != arith.meter.integer(1)? {
        return Err(ProbabilityDocumentError::Malformed);
    }
    Ok(sum)
}

fn choose_extreme(
    mut candidates: Vec<Rational>,
    minimum: bool,
    meter: &ProbabilityCheck<'_>,
) -> Result<Rational, ProbabilityDocumentError> {
    let Some(mut best) = candidates.pop() else {
        return Err(ProbabilityDocumentError::Malformed);
    };
    for value in candidates {
        let better = if minimum {
            meter.lt(&value, &best)?
        } else {
            meter.gt(&value, &best)?
        };
        if better {
            best = value;
        }
    }
    Ok(best)
}

#[implements("FR-203-AC-30")]
pub(super) fn check(
    system: &ModelSystem<'_>,
    claims: &[CheckedProbabilisticClaim],
    item: &ObligationIdentity,
    bytes: &[u8],
    limits: ProbabilityDocumentLimits,
    cancel: &Cancel,
    scope: super::DocumentCheckScope<'_, '_>,
) -> Result<ExactProbabilityCertificateCheck, ProbabilityDocumentError> {
    check_in_role(
        system,
        claims,
        item,
        bytes,
        limits,
        cancel,
        scope,
        OnEachDocumentRole::Claim,
    )
}

#[allow(clippy::too_many_arguments)]
#[implements("FR-203-AC-30", "FR-875-AC-4")]
fn check_in_role(
    system: &ModelSystem<'_>,
    claims: &[CheckedProbabilisticClaim],
    item: &ObligationIdentity,
    bytes: &[u8],
    limits: ProbabilityDocumentLimits,
    cancel: &Cancel,
    scope: super::DocumentCheckScope<'_, '_>,
    role: OnEachDocumentRole,
) -> Result<ExactProbabilityCertificateCheck, ProbabilityDocumentError> {
    let own_bounds = ProbabilityBounds::new(&limits, cancel);
    scope.within(&own_bounds, |meter| {
        let document = decode(bytes, limits, cancel, meter)?;
        if &document.identity != item {
            return Err(ProbabilityDocumentError::IdentityMismatch);
        }
        if role == OnEachDocumentRole::Refutation && !matches!(&document.mode, Mode::Optimum { .. })
        {
            return Err(ProbabilityDocumentError::MalformedMember("mode"));
        }
        // A `ratio` document offered for a claim under every scheduler or a free
        // delay is malformed at `mode`: the profile is a workload's (FR-201).
        if matches!(document.mode, Mode::Ratio { .. })
            && free_scheduler(system, claims, item, cancel)?
        {
            return Ok(reject(
                ProbabilityCertificateRule::Malformed,
                ProbabilityCertificateLocus::Member("mode"),
            ));
        }
        let subject = subject(system, claims, item, cancel, meter)?;
        if matches!(&document.mode, Mode::Optimum { .. }) {
            let expected = match (subject.workload.is_some(), subject.bound) {
                (false, Bound::AtLeast(_)) => ProbabilityObjective::Minimum,
                (false, Bound::AtMost(_)) => ProbabilityObjective::Maximum,
                (true, Bound::AtLeast(_)) => ProbabilityObjective::WorkloadMinimum,
                (true, Bound::AtMost(_)) => ProbabilityObjective::WorkloadMaximum,
            };
            if document.optimization != expected {
                return Err(ProbabilityDocumentError::OptimizationMismatch);
            }
        }
        let preliminary = rebuilt::build(system, &subject, limits, cancel, meter)?;
        let mut reset_process = false;
        if matches!(&document.mode, Mode::Optimum { .. }) {
            for root in &preliminary.roots {
                let starts_waiting = preliminary
                    .nodes
                    .get(&root.key)
                    .is_some_and(|node| !node.active);
                if starts_waiting && rebuilt::reaches_activation(&preliminary, &root.key, cancel)? {
                    reset_process = true;
                    break;
                }
            }
        }
        let initial_count = preliminary
            .roots
            .iter()
            .map(|root| root.initial)
            .collect::<BTreeSet<_>>()
            .len();
        let root_indexed = reset_process && initial_count > 1;
        let mut graph = if root_indexed {
            rebuilt::build_with_root_index(system, &subject, limits, cancel, meter, true)?
        } else {
            preliminary
        };
        if graph.roots.is_empty() {
            return Err(ProbabilityDocumentError::Unsupported);
        }
        if matches!(&document.mode, Mode::Optimum { .. }) {
            // Vacuous instances have no conditioned value or reset policy. Prove
            // their vacuity from the rebuilt graph before checking offered rows.
            let mut retained = BTreeSet::new();
            for root in std::mem::take(&mut graph.roots) {
                if !rebuilt::reaches_activation(&graph, &root.key, cancel)? {
                    continue;
                }
                let mut stack = vec![root.key.clone()];
                while let Some(key) = stack.pop() {
                    poll(cancel)?;
                    if !retained.insert(key.clone()) {
                        continue;
                    }
                    let node = graph
                        .nodes
                        .get(&key)
                        .ok_or(ProbabilityDocumentError::Malformed)?;
                    stack.extend(node.next.iter().map(|(next, _)| next.clone()));
                }
                graph.roots.push(root);
            }
            graph.nodes.retain(|key, _| retained.contains(key));
            if graph.roots.is_empty() {
                return Err(ProbabilityDocumentError::Malformed);
            }
            return check_optimum_document(OptimumCheckContext {
                system,
                subject: &subject,
                graph: &graph,
                mode: document.mode,
                bytes,
                limits,
                cancel,
                meter,
                role,
            });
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
                            document: meter.copy_document(bytes),
                            side,
                        },
                    ),
                });
            }
            Mode::Ratio {
                numerator,
                denominator,
            } => (numerator, denominator),
            Mode::Optimum { .. } => return Err(ProbabilityDocumentError::Malformed),
        };
        let mut arith = Arith {
            meter,
            cancel,
            limits,
        };
        // Shape and coverage of both parts, before any arithmetic.
        let mut covered: Vec<(Part, Rows, BTreeMap<Key, u64>)> = Vec::with_capacity(2);
        for (part, rows) in [
            (Part::Numerator, numerator),
            (Part::Denominator, denominator),
        ] {
            let mut values = Rows::new();
            for row in &rows.values {
                values.insert(row.state.clone(), meter.copy(&row.value)?);
            }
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
                            .ok_or(ProbabilityDocumentError::Malformed)
                            .and_then(|value| meter.copy(value))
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
                if positive(value) && !target {
                    let rank = ranks.get(key).ok_or(ProbabilityDocumentError::Malformed)?;
                    let progress = node.next.iter().any(|(to, _)| {
                        values.get(to).is_some_and(positive)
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
                    if !meets(subject.bound, value, meter)?
                        && missed.as_ref().is_none_or(|known| root.key < *known)
                    {
                        missed = Some(root.key.clone());
                    }
                    let worse = match (&least, subject.bound) {
                        (None, _) => true,
                        (Some(known), Bound::AtLeast(_)) => meter.lt(value, known)?,
                        (Some(known), Bound::AtMost(_)) => meter.gt(value, known)?,
                    };
                    if worse {
                        least = Some(meter.copy(value)?);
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
        Ok(ExactProbabilityCertificateCheck::Accepted(Box::new(
            ExactProbabilityAcceptance {
                initial_values: Some(CheckedInitialValues {
                    values: coverage,
                    bindings,
                    instances: Some(instances),
                }),
                bound: None,
                policy: Vec::new(),
                value: least,
                side,
                certificate: ExactProbabilityCertificate {
                    values: rows_of(&numerator, meter)?,
                },
                document: meter.copy_document(bytes),
            },
        )))
    })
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
    scope: super::DocumentCheckScope<'_, '_>,
) -> Result<ExactProbabilityCertificateCheck, ProbabilityDocumentError> {
    check_timed_windows_mode(system, claims, item, bytes, limits, cancel, scope, true)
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
    scope: super::DocumentCheckScope<'_, '_>,
    enforce_bound: bool,
) -> Result<ExactProbabilityCertificateCheck, ProbabilityDocumentError> {
    let own_bounds = ProbabilityBounds::new(&limits, cancel);
    scope.within(&own_bounds, |meter| {
        let mut storage = 0_u64;
        let (identity, roots) = decode_timed_windows(bytes, limits, cancel, meter)?;
        if &identity != item {
            return Err(ProbabilityDocumentError::IdentityMismatch);
        }
        if !crate::probability_certificate::claims_match_evaluator(system, claims) {
            return Err(ProbabilityDocumentError::IdentityMismatch);
        }
        let claim = bind_claim(claims, item, cancel)?;
        if !claim.activation().is_each()
            || !super::timed::is_window_claim(claim)
            || !matches!(claim.scheduler(), ProbScheduler::Workload(_))
            || !claim.fairness().is_empty()
        {
            return Err(ProbabilityDocumentError::Unsupported);
        }
        let bound = match &claim.form() {
            ProbForm::Probability { bound, .. } | ProbForm::MeanOfFraction { bound, .. } => bound,
            _ => return Err(ProbabilityDocumentError::Unsupported),
        };
        let timed = fsl_eval::simulation::model::TimedSystem::new(
            system,
            &claim.subject().alias,
            &meter.ctx(),
        )
        .map_err(|refusal| {
            super::refutation::timed_refusal(refusal, meter)
                .map_or_else(|error| error, |_| ProbabilityDocumentError::Unsupported)
        })?;
        let scale = super::timed::window_digital_scale(system, &timed, claim, limits, cancel)?;
        let starts = timed
            .initial(&meter.ctx())
            .map_err(|stop| super::timed::expansion_stop(meter, stop))?;
        let instances = Instances::of(system, claim, meter)?;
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
                        claim,
                        initial.clone(),
                        reference,
                        references,
                        scale,
                        limits,
                        cancel,
                        meter,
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
                        let (checked, checked_initial) =
                            super::timed::check_window_from_activation(
                                system, claims, item, inner, start, reference, limits, cancel,
                                scope,
                            )?;
                        if &checked_initial != window_initial {
                            return Err(ProbabilityDocumentError::Malformed);
                        }
                        let value = match checked {
                            ExactProbabilityCertificateCheck::Accepted(accepted) => {
                                meter.copy(accepted.value())?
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
                        meter,
                        cancel,
                    )?;
                    if value.is_some() {
                        any_activated = true;
                    }
                    if let Some(value) = &value {
                        if enforce_bound && !meets(bound, value, meter)? {
                            return Ok(reject(
                                ProbabilityCertificateRule::ThresholdMissed,
                                ProbabilityCertificateLocus::ProductState(root.initial.clone()),
                            ));
                        }
                        let worse = match (&least, bound) {
                            (None, _) => true,
                            (Some(known), Bound::AtLeast(_)) => meter.lt(value, known)?,
                            (Some(known), Bound::AtMost(_)) => meter.gt(value, known)?,
                        };
                        if worse {
                            least = Some(meter.copy(value)?);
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
                    document: meter.copy_document(bytes),
                    side,
                },
            ));
        };
        Ok(ExactProbabilityCertificateCheck::Accepted(Box::new(
            ExactProbabilityAcceptance {
                initial_values: Some(CheckedInitialValues {
                    values: coverage,
                    bindings,
                    instances: Some(instance_values),
                }),
                bound: None,
                policy: Vec::new(),
                value,
                side,
                certificate: ExactProbabilityCertificate { values: Vec::new() },
                document: meter.copy_document(bytes),
            },
        )))
    })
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
mod tests {
    use super::*;
    use fsl_replay_base::test_support::prelude::*;
    use ix_trace_rs::trace;

    #[trace("FR-201-AC-54")]
    #[test]
    fn reset_policy_admits_only_its_two_complete_action_forms() {
        assert_eq!(
            reset_policy_action(r#"["reset"]"#).unwrap(),
            crate::ProductAction::Reset
        );
        let identity = r#"["identity",[{"node":"op","package":"p"},{"key":"x","type":"T"},[]]]"#;
        let crate::ProductAction::Identity(schedule) = reset_policy_action(identity).unwrap()
        else {
            panic!("the supplied identity is retained as a native Schedule");
        };
        assert_eq!(
            schedule.as_bytes(),
            br#"[{"node":"op","package":"p"},{"key":"x","type":"T"},[]]"#
        );
        for text in [
            r#"["delay"]"#,
            r#"["reset",0]"#,
            r#"["identity"]"#,
            r#"["identity",[{},{}]]"#,
            r#"["identity",[{},null,[]]]"#,
            r#"["identity",[{}, {}, {}]]"#,
            r#"{"reset":true}"#,
        ] {
            assert!(
                matches!(
                    reset_policy_action(text),
                    Err(ProbabilityDocumentError::MalformedMember("policy"))
                ),
                "{text}"
            );
        }
    }

    fn test_walk(states: BTreeMap<Key, WalkState>, root: Key) -> Walk {
        Walk {
            root,
            states,
            models: BTreeMap::new(),
        }
    }

    fn fraction(numerator: u64, denominator: u64) -> Rational {
        fixture_rational(
            i64::try_from(numerator).unwrap(),
            i64::try_from(denominator).unwrap(),
        )
    }

    fn test_limits() -> ProbabilityDocumentLimits {
        ProbabilityDocumentLimits {
            bytes: 1_000_000,
            storage_bytes: 1_000_000,
            states: 10_000,
            edges: 100_000,
            scalar_bits: 512,
            state_edge_visits: 10_000_000,
        }
    }

    fn active_state(choices: Vec<Vec<(Key, Rational)>>, terminal: Option<bool>) -> WalkState {
        WalkState {
            active: true,
            terminal,
            edges: Vec::new(),
            choices,
            choice_ids: Vec::new(),
        }
    }

    #[trace("FR-196-AC-16")]
    #[test]
    fn reset_candidates_cover_each_member_of_a_waiting_end_component() {
        let u = ProbabilityProductKey::from_canonical_bytes(b"u".to_vec());
        let v = ProbabilityProductKey::from_canonical_bytes(b"v".to_vec());
        let active = ProbabilityProductKey::from_canonical_bytes(b"active".to_vec());
        let waiting = BTreeSet::from([u.clone(), v.clone()]);
        let choices = BTreeMap::from([
            (
                u.clone(),
                vec![
                    vec![(v.clone(), rational(1))],
                    vec![(active.clone(), rational(1))],
                ],
            ),
            (
                v.clone(),
                vec![vec![(u.clone(), rational(1))], vec![(active, rational(1))]],
            ),
        ]);
        let own_limits = test_limits();
        let own_bounds = ProbabilityBounds::new(&own_limits, &Cancel::new());
        let own_check = ProbabilityCheck::start(&own_bounds);
        assert_eq!(
            waiting_end_component_members(&waiting, &choices, &own_check, &Cancel::new(),)
                .expect("the two-state SCC is finite"),
            waiting,
            "u and v each have a closed action inside the same waiting SCC"
        );
    }

    #[trace("FR-196-AC-16")]
    #[test]
    fn reset_candidates_keep_separate_closed_components_and_skip_nonprogress() {
        let u = ProbabilityProductKey::from_canonical_bytes(b"u".to_vec());
        let v = ProbabilityProductKey::from_canonical_bytes(b"v".to_vec());
        let w = ProbabilityProductKey::from_canonical_bytes(b"w".to_vec());
        let dead = ProbabilityProductKey::from_canonical_bytes(b"dead".to_vec());
        let active = ProbabilityProductKey::from_canonical_bytes(b"active".to_vec());
        let waiting = BTreeSet::from([u.clone(), v.clone(), w.clone(), dead.clone()]);
        let choices = BTreeMap::from([
            (
                u.clone(),
                vec![
                    vec![(v.clone(), rational(1))],
                    vec![(active.clone(), rational(1))],
                ],
            ),
            (
                v.clone(),
                vec![
                    vec![(u.clone(), rational(1))],
                    vec![(active.clone(), rational(1))],
                ],
            ),
            (
                w.clone(),
                vec![
                    vec![(w.clone(), rational(1))],
                    vec![(active.clone(), rational(1))],
                ],
            ),
            (dead.clone(), vec![vec![(active, rational(1))]]),
        ]);
        let own_limits = test_limits();
        let own_bounds = ProbabilityBounds::new(&own_limits, &Cancel::new());
        let own_check = ProbabilityCheck::start(&own_bounds);
        assert_eq!(
            waiting_end_component_members(
                &waiting,
                &choices,
                &own_check,
                &Cancel::new(),
            )
            .expect("the closed supports are finite"),
            BTreeSet::from([u, v, w]),
            "u/v form one multi-state component, w a separate closed component, and dead has no closed support"
        );
    }

    #[trace("FR-196-AC-16")]
    #[test]
    fn reset_policy_storage_is_refused_before_dense_matrix_allocation() {
        let u = ProbabilityProductKey::from_canonical_bytes(b"u".to_vec());
        let v = ProbabilityProductKey::from_canonical_bytes(b"v".to_vec());
        let waiting = BTreeSet::from([u.clone(), v.clone()]);
        let choices = BTreeMap::from([
            (u.clone(), vec![vec![(v.clone(), rational(1))]]),
            (v.clone(), vec![vec![(u.clone(), rational(1))]]),
        ]);
        let policy = BTreeMap::from([(u.clone(), 0), (v.clone(), 0)]);
        let post = BTreeMap::new();
        let limits = ProbabilityDocumentLimits {
            bytes: 1_000,
            storage_bytes: 0,
            states: 10,
            edges: 10,
            scalar_bits: 64,
            state_edge_visits: 10_000_000,
        };
        let own_bounds = ProbabilityBounds::new(&limits, &Cancel::new());
        let own_check = ProbabilityCheck::start(&own_bounds);
        assert!(matches!(
            evaluate_reset_policy(
                &waiting,
                &choices,
                &policy,
                &post,
                limits,
                &own_check,
                &Cancel::new(),
            ),
            Err(ProbabilityDocumentError::Limit {
                limit: ProbabilityDocumentLimit::StorageBytes,
                bound: 0,
                actual,
            }) if actual > 0
        ));
    }

    #[trace("FR-196-AC-16")]
    #[test]
    fn reset_policy_cancellation_is_observed_before_dense_matrix_allocation() {
        let u = ProbabilityProductKey::from_canonical_bytes(b"u".to_vec());
        let v = ProbabilityProductKey::from_canonical_bytes(b"v".to_vec());
        let waiting = BTreeSet::from([u.clone(), v.clone()]);
        let choices = BTreeMap::from([
            (u.clone(), vec![vec![(v.clone(), rational(1))]]),
            (v.clone(), vec![vec![(u.clone(), rational(1))]]),
        ]);
        let policy = BTreeMap::from([(u.clone(), 0), (v.clone(), 0)]);
        let post = BTreeMap::new();
        let limits = ProbabilityDocumentLimits {
            bytes: 1_000,
            storage_bytes: 8_000,
            states: 10,
            edges: 10,
            scalar_bits: 64,
            state_edge_visits: 10_000_000,
        };
        let cancel = Cancel::new();
        cancel.cancel(filament_exact::CancelCause::Deadline);
        let own_bounds = ProbabilityBounds::new(&limits, &cancel);
        let own_check = ProbabilityCheck::start(&own_bounds);
        assert!(matches!(
            evaluate_reset_policy(&waiting, &choices, &policy, &post, limits, &own_check, &cancel,),
            Err(ProbabilityDocumentError::Stopped(record))
            if record.cause == fsl_foundation::stop_record::StopCause::Deadline
        ));
    }

    #[trace("FR-196-AC-16")]
    #[test]
    fn exact_post_rejects_a_forged_positive_active_self_loop() {
        let state = ProbabilityProductKey::from_canonical_bytes(b"active-self-loop".to_vec());
        let graph = rebuilt::Graph {
            nodes: BTreeMap::from([(
                state.clone(),
                rebuilt::Node {
                    active: true,
                    leaf: None,
                    next: vec![(state.clone(), rational(1))],
                    choices: vec![vec![(state.clone(), rational(1))]],
                    choice_ids: vec![None],
                },
            )]),
            roots: Vec::new(),
        };
        let forged = BTreeMap::from([(state.clone(), rational(1))]);
        let limits = test_limits();
        let own_bounds = ProbabilityBounds::new(&limits, &Cancel::new());
        let own_check = ProbabilityCheck::start(&own_bounds);
        let meter = &own_check;
        let rejection = check_cyclic_post_values(&graph, &forged, false, meter, &Cancel::new())
            .expect("the finite cyclic checker settles")
            .expect("a positive fixed point in a closed non-target component is rejected");
        assert_eq!(
            rejection.rule,
            ProbabilityCertificateRule::InequalityFails,
            "the forged one violates exact qualitative reachability"
        );
        assert_eq!(
            rejection.at,
            ProbabilityCertificateLocus::ProductPart {
                key: state,
                part: ProbabilityCertificatePart::Post,
            },
            "the failure is attributed to post before reset checks"
        );
    }

    #[trace("FR-196-AC-16")]
    #[test]
    fn exact_post_solves_cyclic_minimum_and_maximum_values_with_ranks() {
        let x = ProbabilityProductKey::from_canonical_bytes(b"x".to_vec());
        let target = ProbabilityProductKey::from_canonical_bytes(b"target".to_vec());
        let dead = ProbabilityProductKey::from_canonical_bytes(b"dead".to_vec());
        let half = fraction(1, 2);
        let quarter = fraction(1, 4);
        let three_quarters = fraction(3, 4);
        let mut states = BTreeMap::from([
            (target.clone(), active_state(Vec::new(), Some(true))),
            (dead.clone(), active_state(Vec::new(), Some(false))),
            (
                x.clone(),
                active_state(
                    vec![
                        vec![
                            (target.clone(), half.fixture_copy()),
                            (x.clone(), half.fixture_copy()),
                        ],
                        vec![
                            (target.clone(), quarter.fixture_copy()),
                            (dead.clone(), three_quarters),
                        ],
                        vec![(x.clone(), rational(1))],
                    ],
                    None,
                ),
            ),
        ]);
        let walk = test_walk(states, x.clone());
        let limits = test_limits();
        let own_bounds = ProbabilityBounds::new(&limits, &Cancel::new());
        let own_check = ProbabilityCheck::start(&own_bounds);
        let meter = &own_check;
        let (maximum, maximum_ranks) =
            post_graph_optimum(&walk, false, limits, meter, &Cancel::new())
                .expect("maximum on the active cycle is finite");
        assert_eq!(maximum[&x], rational(1));
        assert_eq!(maximum[&target], rational(1));
        assert_eq!(maximum[&dead], rational(0));
        assert_eq!(maximum_ranks[&x], 1);
        assert_eq!(maximum_ranks[&target], 0);
        let mut rebuilt_graph = rebuilt::Graph {
            nodes: BTreeMap::from([
                (
                    target.clone(),
                    rebuilt::Node {
                        active: true,
                        leaf: Some(true),
                        next: Vec::new(),
                        choices: Vec::new(),
                        choice_ids: Vec::new(),
                    },
                ),
                (
                    dead.clone(),
                    rebuilt::Node {
                        active: true,
                        leaf: Some(false),
                        next: Vec::new(),
                        choices: Vec::new(),
                        choice_ids: Vec::new(),
                    },
                ),
                (
                    x.clone(),
                    rebuilt::Node {
                        active: true,
                        leaf: None,
                        next: Vec::new(),
                        choices: walk.states[&x]
                            .choices
                            .iter()
                            .map(|rows| {
                                rows.iter()
                                    .map(|(key, value)| (key.clone(), value.fixture_copy()))
                                    .collect()
                            })
                            .collect(),
                        choice_ids: Vec::new(),
                    },
                ),
            ]),
            roots: Vec::new(),
        };
        assert!(
            check_cyclic_post_values(&rebuilt_graph, &maximum, false, meter, &Cancel::new(),)
                .expect("independent maximum post check")
                .is_none()
        );

        let (minimum, minimum_ranks) =
            post_graph_optimum(&walk, true, limits, meter, &Cancel::new())
                .expect("minimum closed-cycle value is finite");
        assert_eq!(minimum[&x], rational(0));
        assert_eq!(minimum_ranks[&x], 0);
        assert_eq!(minimum_ranks[&target], 0);
        let zero_minimum_check =
            check_cyclic_post_values(&rebuilt_graph, &minimum, true, meter, &Cancel::new())
                .expect("independent zero minimum post check");
        assert_eq!(zero_minimum_check, None, "minimum cycle is exact");

        let mut positive_states: BTreeMap<_, _> = walk
            .states
            .iter()
            .map(|(key, state)| {
                (
                    key.clone(),
                    WalkState {
                        active: state.active,
                        terminal: state.terminal,
                        edges: Vec::new(),
                        choices: state
                            .choices
                            .iter()
                            .map(|rows| {
                                rows.iter()
                                    .map(|(key, value)| (key.clone(), value.fixture_copy()))
                                    .collect()
                            })
                            .collect(),
                        choice_ids: Vec::new(),
                    },
                )
            })
            .collect();
        positive_states.get_mut(&x).expect("x state").choices.pop();
        let positive_minimum_walk = test_walk(positive_states, x.clone());
        rebuilt_graph.nodes.get_mut(&x).expect("rebuilt x").choices = positive_minimum_walk.states
            [&x]
            .choices
            .iter()
            .map(|rows| {
                rows.iter()
                    .map(|(key, value)| (key.clone(), value.fixture_copy()))
                    .collect()
            })
            .collect();
        let (positive_minimum, positive_minimum_ranks) =
            post_graph_optimum(&positive_minimum_walk, true, limits, meter, &Cancel::new())
                .expect("minimum positive cyclic reachability value is finite");
        assert_eq!(positive_minimum[&x], quarter);
        assert_eq!(positive_minimum_ranks[&x], 1);
        assert!(check_cyclic_post_values(
            &rebuilt_graph,
            &positive_minimum,
            true,
            meter,
            &Cancel::new(),
        )
        .expect("independent positive minimum post check")
        .is_none());
    }
}
#[cfg(test)]
mod window_root_tests {
    use super::*;
    use filament_exact::{EffectiveId, ObjectId, OriginalDeclarationKey, Rational, UniverseId};
    use fsl_replay_base::test_support::prelude::*;
    use ix_trace_rs::trace;

    fn key(tag: u8) -> ProbabilityProductKey {
        ProbabilityProductKey::from_canonical_bytes(vec![tag])
    }

    fn value(numerator: i64, denominator: i64) -> Rational {
        fixture_rational(numerator, denominator)
    }

    fn instance(name: &str) -> ObjectReference {
        let fixture = FixtureContext::new();
        let universe =
            UniverseId::construct(crate::fixture_node(2), fixture.bounds(), fixture.storage())
                .expect("the fixture universe is admitted");
        let original = OriginalDeclarationKey::construct(
            "test/timed".to_owned(),
            "Call".to_owned(),
            fixture.bounds(),
            fixture.storage(),
        )
        .expect("the fixture declaration is admitted");
        let effective = EffectiveId::construct(None, original, fixture.bounds(), fixture.storage())
            .expect("the fixture effective type is admitted");
        let object = ObjectId::construct(name.to_owned(), fixture.bounds(), fixture.storage())
            .expect("the fixture object identity is admitted");
        ObjectReference::construct(
            universe,
            effective,
            object,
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
                value: Some(result.fixture_copy()),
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
        let identity = ObligationIdentity::new(crate::fixture_node(2), None, 0);
        let document = OnEachWindowDocument {
            identity: identity.clone(),
            roots: vec![
                root(instance("c"), value(1, 4)),
                root(instance("d"), value(3, 4)),
            ],
        };
        let cancel = Cancel::new();
        let limits = ProbabilityDocumentLimits {
            bytes: 1_000_000,
            storage_bytes: 8_000_000,
            states: 100,
            edges: 100,
            scalar_bits: 128,
            state_edge_visits: 10_000_000,
        };
        let bounds = ProbabilityBounds::new(&limits, &cancel);
        let meter = ProbabilityCheck::start(&bounds);
        let bytes = write_on_each_window_document(&document, limits, &cancel).unwrap();
        let wire: WireOnEachWindow = serde_json::from_slice(&bytes).unwrap();
        assert_eq!(identity_of(wire.identity, &meter).unwrap(), identity);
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
                    value: Some(result.fixture_copy()),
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

    /// Two roots whose base64url text order is the reverse of their decoded
    /// key order. The writer orders roots by the decoded key, as the reader
    /// requires.
    #[trace("TC-709", "FR-204-AC-57")]
    #[test]
    fn timed_window_roots_written_in_decoded_key_order_read_back() {
        // Model-state keys that differ only in one identity letter, so the
        // byte order of the keys is the letter order; take the first pair
        // whose base64url text sorts the other way.
        let named = |letter: char| {
            let mut model: serde_json::Value =
                serde_json::from_slice(super::super::tests::model_bytes(0)).unwrap();
            model["semantic"]["entries"][0]["value"]["entries"][0]["key"]["identity"] =
                serde_json::Value::String(letter.to_string());
            model_state_product_key(None, &serde_json::to_vec(&model).unwrap()).unwrap()
        };
        let encoded = |key: &ProbabilityProductKey| URL_SAFE_NO_PAD.encode(key.as_bytes());
        let (low, high) = ('a'..='z')
            .flat_map(|first| ('a'..='z').map(move |second| (first, second)))
            .map(|(first, second)| (named(first), named(second)))
            .find(|(low, high)| low < high && encoded(high) < encoded(low))
            .expect("some letter pair sorts differently as bytes and as text");
        let rooted = |initial: &ProbabilityProductKey, result: Rational| {
            let mut window = root(instance("c"), result);
            window.initial = initial.clone();
            window.reset.values[0].state = initial.clone();
            window
        };
        let identity = ObligationIdentity::new(crate::fixture_node(2), None, 0);
        // Given high first, so the writer must reorder to decoded-key order.
        let document = OnEachWindowDocument {
            identity: identity.clone(),
            roots: vec![rooted(&high, value(3, 4)), rooted(&low, value(1, 4))],
        };
        let limits = ProbabilityDocumentLimits {
            bytes: 1_000_000,
            storage_bytes: 8_000_000,
            states: 100,
            edges: 100,
            scalar_bits: 128,
            state_edge_visits: 10_000_000,
        };
        let cancel = Cancel::new();
        let bytes = write_on_each_window_document(&document, limits, &cancel).unwrap();
        let wire: WireOnEachWindow = serde_json::from_slice(&bytes).unwrap();
        let written: Vec<_> = wire.roots.iter().map(|root| root.initial.clone()).collect();
        assert_eq!(written, [encoded(&low), encoded(&high)]);
        assert_eq!(
            timed_window_identity(&bytes, limits, &cancel).unwrap(),
            identity
        );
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
                value: Some(result.fixture_copy()),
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

    /// The conditional ratio, vacuous and optimum documents are written through
    /// the in-order canonical writer, which refuses any member that is not in
    /// RFC 8785 order, and the bytes are canonical (they re-read byte for byte).
    #[trace("FR-201-AC-9", "FR-255-AC-1", "FR-196-AC-28")]
    #[test]
    fn conditional_documents_are_written_in_rfc_8785_member_order() {
        let cancel = Cancel::new();
        let limits = super::super::tests::limits();
        let bounds = ProbabilityBounds::new(&limits, &cancel);
        let meter = ProbabilityCheck::start(&bounds);
        let identity = ObligationIdentity::new(
            crate::fixture_node(1),
            Some(crate::ModelIdentity::new("model".to_owned())),
            0,
        );
        let state = super::super::tests::fixture_key(0);
        let rows = vec![ExactProbabilityValue {
            state: state.clone(),
            value: fixture_rational(1, 2),
        }];
        let ranks = vec![(state.clone(), 3_u64)];
        let policy = vec![(state, serde_json::json!(["deterministic", "act"]))];

        let ratio = encode(
            &identity,
            Some(Parts {
                numerator: &rows,
                denominator: &rows,
                ranking: &ranks,
            }),
            limits,
            &cancel,
            &meter,
        )
        .expect("the ratio document is in RFC 8785 order");
        let vacuous = encode(&identity, None, limits, &cancel, &meter)
            .expect("the vacuous document is in RFC 8785 order");
        let optimum = encode_optimum(
            OptimumDocumentRows {
                identity: &identity,
                optimization: "maximum",
                post: &rows,
                post_ranks: &ranks,
                reset: &rows,
                reset_ranks: &ranks,
                reset_policy: &policy,
            },
            limits,
            &cancel,
            &meter,
        )
        .expect("the optimum document is in RFC 8785 order");

        for bytes in [&ratio, &vacuous, &optimum] {
            let document = filament_canonical::read(bytes, u64::MAX).expect("canonical text");
            assert_eq!(
                &filament_canonical::to_vec(&document, filament_canonical::Limits::new(u64::MAX))
                    .expect("re-encodes"),
                bytes,
                "the written bytes are the canonical bytes"
            );
        }
    }

    #[test]
    fn branching_evidence_trails_append_one_edge_and_preserve_prefix_order() {
        let mut nodes = Vec::new();
        let mut prefix = Trail::default();
        for edge in 0..512 {
            prefix = prefix.append(&mut nodes, edge);
        }
        let first = prefix.append(&mut nodes, 10_001);
        let second = prefix.append(&mut nodes, 10_002);

        let ordered = |trail: Trail| {
            let mut reversed = Vec::new();
            let mut cursor = trail.tail;
            while let Some(index) = cursor {
                let node = &nodes[index];
                reversed.push(node.edge);
                cursor = node.parent;
            }
            reversed.reverse();
            reversed
        };
        let first = ordered(first);
        let second = ordered(second);
        assert_eq!(nodes.len(), 514, "each extension stores one new edge");
        assert_eq!(first.len(), 513);
        assert_eq!(second.len(), 513);
        assert_eq!(first[..512], (0..512).collect::<Vec<_>>());
        assert_eq!(first[512], 10_001);
        assert_eq!(second[512], 10_002);
        eprintln!(
            "QSL-5142 on-each-trails shared_prefix_nodes=512 branch_nodes=2 emitted_path_steps={}",
            first.len() + second.len(),
        );
    }
}
