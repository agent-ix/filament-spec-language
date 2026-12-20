// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-202's counterexample role for untimed unwindowed `eventually` and
//! expected-reward claims: a `lower` or `upper` subsystem certificate in the
//! value-bounds shape, checked over the chain the workload or the witness
//! scheduler induces, then compared strictly against the claim's bound.
//!
//! The base objective is the claim's own exact cyclic profile objective,
//! derived here from the checked subject on both the writing and the checking
//! side. An event-avoidance `lower` certificate (FSpec FR-412) bounds the
//! probability of reaching the event-free bottom components of the induced
//! chain, which this checker derives itself; no producer component list or
//! qualitative set is read.

use super::*;
use crate::probability_certificate::{copy_bound, positive};
pub(crate) use crate::proof_result::claim_forms::SubsystemBoundKind;
use fsl_replay_base::proof_result::claim_forms::SubsystemBoundKindExt as _;
use ix_trace_rs::implements;

type RandomizedSchedule = BTreeMap<ProbabilityProductKey, Vec<(usize, Rational)>>;

/// Whether the claim's subject has no timed model. A stop while placing the
/// subject is the error, never `false`.
pub(super) fn untimed(
    system: &ModelSystem<'_>,
    claim: &CheckedProbabilisticClaim,
    meter: &ProbabilityCheck<'_>,
) -> Result<bool, ProbabilityDocumentError> {
    use fsl_eval::simulation::model::{TimedSubjectRefusal, TimedSystem};
    match TimedSystem::for_subject(system, claim.subject(), &meter.ctx()) {
        Ok(_) => Ok(false),
        Err(refusal) => Ok(matches!(
            timed_refusal(refusal, meter)?,
            TimedSubjectRefusal::NoTimedModel { .. }
        )),
    }
}

/// A timed-subject refusal that is a kernel stop or a cancellation, as its
/// error; every other refusal is returned for the caller to classify.
pub(super) fn timed_refusal(
    refusal: fsl_eval::simulation::model::TimedSubjectRefusal,
    meter: &ProbabilityCheck<'_>,
) -> Result<fsl_eval::simulation::model::TimedSubjectRefusal, ProbabilityDocumentError> {
    use fsl_eval::simulation::model::TimedSubjectRefusal;
    match refusal {
        TimedSubjectRefusal::Construction(stop) => Err(stop.into()),
        TimedSubjectRefusal::Cancelled(cause) => Err(ProbabilityDocumentError::Cancelled(cause)),
        TimedSubjectRefusal::NotSimulated(fsl_eval::simulation::NotSimulated::Stopped(stop)) => {
            Err(meter.stop_error(stop))
        }
        other => Ok(other),
    }
}

/// Owned copies of certified state values, under the check's bounds.
pub(super) fn copy_values(
    values: &[ExactProbabilityValue],
    meter: &ProbabilityCheck<'_>,
) -> Result<Vec<ExactProbabilityValue>, ProbabilityDocumentError> {
    let mut copies = Vec::new();
    meter.kernel(crate::certificate::exact_ops::growth(
        &mut copies,
        values.len(),
        meter,
    ))?;
    for row in values {
        copies.push(ExactProbabilityValue {
            state: row.state.clone(),
            value: meter.copy(&row.value)?,
        });
    }
    Ok(copies)
}

/// A refused state key as the document error; a kernel stop keeps its record.
pub(super) fn state_key_error(
    error: fsl_eval::simulation::StateKeyError,
    meter: &ProbabilityCheck<'_>,
) -> ProbabilityDocumentError {
    match error {
        fsl_eval::simulation::StateKeyError::Encoding(refusal) => {
            ProbabilityDocumentError::KeyEncoding(refusal)
        }
        fsl_eval::simulation::StateKeyError::Stopped(stop) => meter.stop_error(stop),
    }
}

/// An owned copy of a scheduled identity, under the check's bounds.
pub(super) fn copy_scheduled(
    identity: &fsl_eval::simulation::model::ScheduledIdentity,
    meter: &ProbabilityCheck<'_>,
) -> Result<fsl_eval::simulation::model::ScheduledIdentity, ProbabilityDocumentError> {
    meter.kernel(fsl_replay_base::product_action::copy_identity(
        identity,
        meter.bounds(),
        meter.storage(),
    ))
}

/// Owned copies of drawn values, under the check's bounds.
pub(super) fn copy_draw(
    values: &[filament_exact::Value],
    meter: &ProbabilityCheck<'_>,
) -> Result<Vec<filament_exact::Value>, ProbabilityDocumentError> {
    let mut copies = Vec::new();
    meter.kernel(crate::certificate::exact_ops::growth(
        &mut copies,
        values.len(),
        meter,
    ))?;
    for value in values {
        copies.push(meter.kernel(value.checked_copy(meter.bounds(), meter.storage()))?);
    }
    Ok(copies)
}

/// Whether `masses` sum to exactly one.
pub(super) fn unit_mass<'r>(
    masses: impl Iterator<Item = &'r Rational>,
    meter: &ProbabilityCheck<'_>,
) -> Result<bool, ProbabilityDocumentError> {
    let mut sum = meter.integer(0)?;
    for mass in masses {
        sum = meter.add(&sum, mass)?;
    }
    Ok(sum == meter.integer(1)?)
}

/// Owned copies of the enabled actions' scheduled identities, in action order.
pub(super) fn copy_identities(
    actions: &[fsl_eval::simulation::model::Action],
    meter: &ProbabilityCheck<'_>,
) -> Result<Vec<fsl_eval::simulation::model::ScheduledIdentity>, ProbabilityDocumentError> {
    let mut copies = Vec::new();
    meter.kernel(crate::certificate::exact_ops::growth(
        &mut copies,
        actions.len(),
        meter,
    ))?;
    for action in actions {
        copies.push(copy_scheduled(&action.identity, meter)?);
    }
    Ok(copies)
}

pub(super) struct ScheduleEvidence<'a> {
    pub(super) graph: &'a CheckerGraph,
    pub(super) reference: Option<&'a ObjectReference>,
    pub(super) rows: &'a [(ProbabilityProductKey, Vec<(crate::ProductAction, Rational)>)],
}

fn unbounded_eventually_predicate(
    formula: &filament_checked::model::probabilistic::CheckedTemporalFormula,
) -> Option<&filament_checked::model::probabilistic::CheckedPredicate> {
    let f = formula.formula();
    let Some(filament_checked::model::temporal::FormulaNode::Unary {
        operator: filament_checked::model::temporal::UnaryTemporal::Eventually,
        interval: None,
        operand,
    }) = f.nodes().get(f.root().index())
    else {
        return None;
    };
    matches!(
        f.nodes().get(operand.index()),
        Some(filament_checked::model::temporal::FormulaNode::Holds)
    )
    .then(|| formula.condition(operand.index()))
    .flatten()
}

fn fair_eventually(claim: &CheckedProbabilisticClaim) -> bool {
    matches!(
        &claim.form(),
        ProbForm::Reach {
            target: ReachTarget::Eventually(_),
            ..
        }
    ) || matches!(
        &claim.form(),
        ProbForm::Probability {
            event: filament_checked::model::probabilistic::Event::Formula {
                formula,
                timed_horizon: None,
                ..
            },
            ..
        } if unbounded_eventually_predicate(formula).is_some()
    )
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct WireBoundObjective {
    profile: String,
    base: Value,
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct WireBoundDocument {
    identity: WireIdentity,
    objective: WireBoundObjective,
    kind: String,
    values: Vec<WireValue>,
    ranking: Option<Vec<WireRank>>,
    policy: Option<Box<serde_json::value::RawValue>>,
}

struct Decoded {
    identity: ObligationIdentity,
    base: Value,
    kind: SubsystemBoundKind,
    values: BTreeMap<ProbabilityProductKey, Rational>,
    ranking: Option<BTreeMap<ProbabilityProductKey, u64>>,
}

struct Subject {
    graph: CheckerGraph,
    reward: Option<super::super::reward::RewardGraph>,
    bound: Bound,
    workload: bool,
    /// Whether a bottom component with no decided state accepts the claim:
    /// `always` keeps P there forever; `eventually` and `until` never reach
    /// their target there.
    undecided_accepts: bool,
    /// The claim's bound object, which every complete key carries.
    reference: Option<ObjectReference>,
    fairness: Vec<filament_semantic_value::fairness::FairnessConstraint>,
}

/// Whether value-bounds bytes wrap a base this role owns rather than FR-1043's
/// finite-horizon measure base.
#[ix_trace_rs::string_edge]
pub(in crate::probability_certificate) fn owns(
    bytes: &[u8],
) -> Result<bool, ProbabilityDocumentError> {
    #[derive(Deserialize)]
    struct Base<'a> {
        #[serde(borrow)]
        profile: &'a str,
    }
    #[derive(Deserialize)]
    struct Objective<'a> {
        #[serde(borrow)]
        base: Base<'a>,
    }
    #[derive(Deserialize)]
    struct Dispatch<'a> {
        #[serde(borrow)]
        objective: Objective<'a>,
    }
    let dispatch: Dispatch<'_> =
        serde_json::from_slice(bytes).map_err(|_| ProbabilityDocumentError::Malformed)?;
    Ok(dispatch.objective.base.profile != super::measure::PROFILE)
}

/// Admit canonical counterexample-role bytes without checking them.
pub(in crate::probability_certificate) fn admit(
    bytes: &[u8],
    limits: ProbabilityDocumentLimits,
    cancel: &Cancel,
) -> Result<(), ProbabilityDocumentError> {
    let own_bounds = ProbabilityBounds::new(&limits, cancel);
    let own_check = ProbabilityCheck::start(&own_bounds);
    let meter = &own_check;
    decode(bytes, limits, cancel, meter).map(|_| ())
}

#[ix_trace_rs::string_edge]
fn decode(
    bytes: &[u8],
    limits: ProbabilityDocumentLimits,
    cancel: &Cancel,
    meter: &ProbabilityCheck<'_>,
) -> Result<Decoded, ProbabilityDocumentError> {
    poll(cancel)?;
    let size = u64::try_from(bytes.len()).unwrap_or(u64::MAX);
    if size > limits.bytes {
        return Err(exceeded(
            ProbabilityDocumentLimit::Bytes,
            limits.bytes,
            size,
        ));
    }
    let parsed = filament_canonical::read_bounded(bytes, limits.bytes, limits.storage_bytes)
        .map_err(|error| match error {
            filament_canonical::ReadError::Limit(limit) => exceeded(
                ProbabilityDocumentLimit::StorageBytes,
                limit.bound,
                limit.required,
            ),
            _ => ProbabilityDocumentError::Malformed,
        })?;
    if filament_canonical::to_vec(&parsed, filament_canonical::Limits::new(limits.bytes))
        .map_err(|_| ProbabilityDocumentError::Malformed)?
        != bytes
    {
        return Err(ProbabilityDocumentError::Noncanonical);
    }
    drop(parsed);
    let wire: WireBoundDocument =
        serde_json::from_slice(bytes).map_err(|_| ProbabilityDocumentError::Malformed)?;
    if wire.objective.profile != super::measure::bounds::PROFILE {
        return Err(ProbabilityDocumentError::Unsupported);
    }
    let kind = match wire.kind.as_str() {
        "lower" => SubsystemBoundKind::Lower,
        "upper" => SubsystemBoundKind::Upper,
        _ => return Err(ProbabilityDocumentError::MalformedMember("kind")),
    };
    if wire.policy.is_some() {
        // The counterexample's own scheduler is the only policy this role reads.
        return Err(ProbabilityDocumentError::MalformedMember("policy"));
    }
    let rows = wire
        .values
        .len()
        .max(wire.ranking.as_ref().map_or(0, Vec::len));
    if rows > limits.states {
        return Err(exceeded(
            ProbabilityDocumentLimit::States,
            u64::try_from(limits.states).unwrap_or(u64::MAX),
            u64::try_from(rows).unwrap_or(u64::MAX),
        ));
    }
    let node = fsl_foundation::node_wire::node_key_from_text(
        wire.identity.node_id.get(),
        meter.bounds(),
        meter.storage(),
    )
    .map_err(|stop| match stop {
        filament_exact::Stop::Semantic(_) => ProbabilityDocumentError::Malformed,
        other => meter.stop_error(other),
    })?;
    let identity = ObligationIdentity::new(
        node,
        wire.identity.model.map(crate::ModelIdentity::new),
        wire.identity.ordinal,
    );
    let mut values = BTreeMap::new();
    let mut previous: Option<ProbabilityProductKey> = None;
    for row in wire.values {
        poll(cancel)?;
        let state = decode_key(&row.state, limits)?;
        if previous.as_ref().is_some_and(|previous| previous >= &state) {
            return Err(ProbabilityDocumentError::MalformedMember("values"));
        }
        previous = Some(state.clone());
        values.insert(
            state,
            reward_ratio(row.value, limits.scalar_bits, true, meter, cancel)?,
        );
    }
    let ranking = match wire.ranking {
        None => None,
        Some(rows) => {
            let mut ranking = BTreeMap::new();
            let mut previous: Option<ProbabilityProductKey> = None;
            for row in rows {
                poll(cancel)?;
                if row.rank > MAX_COUNT {
                    return Err(ProbabilityDocumentError::MalformedMember("ranking"));
                }
                let state = decode_key(&row.state, limits)?;
                if previous.as_ref().is_some_and(|previous| previous >= &state) {
                    return Err(ProbabilityDocumentError::MalformedMember("ranking"));
                }
                previous = Some(state.clone());
                ranking.insert(state, row.rank);
            }
            Some(ranking)
        }
    };
    Ok(Decoded {
        identity,
        base: wire.objective.base,
        kind,
        values,
        ranking,
    })
}

struct SubjectInput<'a, 's, 'm> {
    system: &'a ModelSystem<'s>,
    claims: &'a [CheckedProbabilisticClaim],
    item: &'a ObligationIdentity,
    witness_binding: Option<&'a ObjectReference>,
    witness_root: &'a ProbabilityProductKey,
    offered_base: &'a Value,
    limits: ProbabilityDocumentLimits,
    cancel: &'a Cancel,
    meter: &'a ProbabilityCheck<'m>,
    storage: &'a mut u64,
}

#[implements("FR-202-AC-51")]
fn subject(input: SubjectInput<'_, '_, '_>) -> Result<Subject, ProbabilityDocumentError> {
    let SubjectInput {
        system,
        claims,
        item,
        witness_binding,
        witness_root,
        offered_base,
        limits,
        cancel,
        meter,
        storage,
    } = input;
    use fsl_eval::simulation::model::{TimedSubjectRefusal, TimedSystem};
    if !crate::probability_certificate::claims_match_evaluator(system, claims) {
        return Err(ProbabilityDocumentError::IdentityMismatch);
    }
    let claim = bind_claim(claims, item, cancel)?;
    if (!claim.fairness().is_empty() && !fair_eventually(claim))
        || fsl_semantics::check::temporal_profile_from_identity(claim.profile().identity())
            != Some(filament_checked::model::temporal::TemporalProfile::InfiniteTrace)
    {
        return Err(ProbabilityDocumentError::Unsupported);
    }
    let timed = TimedSystem::for_subject(system, claim.subject(), &meter.ctx());
    match timed {
        Err(TimedSubjectRefusal::NoTimedModel { .. }) => {}
        Err(TimedSubjectRefusal::Construction(stop)) => return Err(stop.into()),
        Err(TimedSubjectRefusal::Cancelled(cause)) => {
            return Err(ProbabilityDocumentError::Cancelled(cause));
        }
        Err(TimedSubjectRefusal::NotSimulated(fsl_eval::simulation::NotSimulated::Stopped(
            stop,
        ))) => return Err(meter.stop_error(stop)),
        _ => return Err(ProbabilityDocumentError::Unsupported),
    }
    let bindings = claim_bindings(system, claim, meter.bounds(), meter.storage())?;
    let reference = match witness_binding {
        Some(reference)
            if bindings
                .iter()
                .any(|binding| &binding.reference == reference) =>
        {
            Some(reference)
        }
        None if bindings.is_empty() => None,
        _ => return Err(ProbabilityDocumentError::IdentityMismatch),
    };
    let workload = claim_workload(system, claim)?;
    let identity = filament_semantic_value::identity_limits::IdentityLimits::default();
    let control = super::super::reward::RewardControl::new(cancel);
    let mut event = None;
    let mut failures = Vec::new();
    let mut undecided_accepts = false;
    let (bound, mut graph, reward) = match &claim.form() {
        ProbForm::ExpectedReward {
            bound,
            reward: name,
            until,
        } => {
            let (graph, _, reward) = super::super::reward::enumerate(
                system,
                claim,
                name,
                until,
                &[reference],
                workload,
                limits,
                cancel,
                identity,
                if workload.is_some() {
                    super::super::reward::RewardProfile::CyclicDtmc
                } else {
                    super::super::reward::RewardProfile::CyclicMdp
                },
                None,
                meter,
                storage,
                &control,
            )?;
            (bound, graph, Some(reward))
        }
        // A failing event is refuted by its violation: `Pr(not eventually E)`
        // past `1 - θ` against `>=`, `Pr(eventually E)` past `θ` against `<=`.
        ProbForm::Reach {
            bound,
            target: ReachTarget::Eventually(predicate),
        } => (
            bound,
            super::super::cyclic::enumerate_graph(
                system,
                Some(predicate),
                reference,
                workload,
                limits,
                cancel,
                identity,
                meter,
                storage,
                true,
                true,
            )?,
            None,
        ),
        ProbForm::Probability {
            bound,
            event:
                filament_checked::model::probabilistic::Event::Formula {
                    formula,
                    timed_horizon: None,
                    ..
                },
        } if unbounded_eventually_predicate(formula).is_some() => (
            bound,
            super::super::cyclic::enumerate_graph(
                system,
                unbounded_eventually_predicate(formula),
                reference,
                workload,
                limits,
                cancel,
                identity,
                meter,
                storage,
                true,
                true,
            )?,
            None,
        ),
        // A failing `>=` state event is refuted by the probability of its
        // violation: reaching a failure state, or for `until` also an
        // undecided bottom component that never reaches its target.
        ProbForm::Reach {
            bound,
            target: target @ (ReachTarget::Until(..) | ReachTarget::Always(_)),
        } => {
            let mut issue = None;
            let enumerated = super::super::state_predicate::enumerate(
                system,
                target,
                reference,
                workload,
                limits,
                cancel,
                meter,
                false,
                &mut |failure| issue = Some(failure),
            );
            let (state_event, graph, derived) = match (enumerated, issue) {
                (Ok(enumerated), _) => enumerated,
                (Err(_), Some(issue)) => {
                    return Err(ProbabilityDocumentError::Build(Box::new(issue)));
                }
                (Err(error), None) => return Err(error),
            };
            event = Some(state_event);
            failures = derived;
            undecided_accepts = matches!(target, ReachTarget::Always(_));
            (bound, graph, None)
        }
        _ => return Err(ProbabilityDocumentError::Unsupported),
    };
    let state_profile = event.is_some();
    let base = ProbabilityCertificateDocument {
        cyclic_dtmc: workload.is_some() && !state_profile,
        identity: item.clone(),
        targets: Vec::new(),
        event,
        failures,
        reward: reward.as_ref().map(|reward| reward.objective.clone()),
        optimization: claim_objective(claim.scheduler(), bound),
        timed: None,
        values: Vec::new(),
        ranking: Vec::new(),
        policy: None,
    };
    let mut admission = ProbabilityKeyAdmission::new(meter, storage, limits.storage_bytes, cancel);
    admit_rooted_base(
        &mut graph,
        witness_root,
        base,
        offered_base,
        limits,
        &mut admission,
    )?;
    Ok(Subject {
        graph,
        reward,
        bound: copy_bound(bound, meter)?,
        workload: workload.is_some(),
        undecided_accepts,
        reference: reference.cloned(),
        fairness: claim.fairness().to_vec(),
    })
}

/// Compare the objective over the named initial's all-action positive support.
/// The graph keeps its complete admitted states for subsequent scheduler checks.
#[implements("FR-202-AC-51")]
fn admit_rooted_base(
    graph: &mut CheckerGraph,
    root: &ProbabilityProductKey,
    mut base: ProbabilityCertificateDocument,
    offered: &Value,
    limits: ProbabilityDocumentLimits,
    admission: &mut ProbabilityKeyAdmission<'_, '_>,
) -> Result<(), ProbabilityDocumentError> {
    root_at(graph, root)?;
    let (targets, failures) = rooted_members(graph, &base.failures, admission)?;
    base.targets = targets;
    base.failures = failures;
    let mdp = base.optimization != ProbabilityObjective::Workload && base.event.is_none();
    let written =
        writer::encode_fair_profile(&base, limits, admission.cancel(), mdp, false, &[], &[])?;
    let written: Value =
        serde_json::from_slice(&written).map_err(|_| ProbabilityDocumentError::Malformed)?;
    let expected = written
        .get("objective")
        .ok_or(ProbabilityDocumentError::Malformed)?;
    if expected != offered {
        return Err(ProbabilityDocumentError::ObjectiveMismatch);
    }
    Ok(())
}

type ObjectiveMembers = (Vec<ProbabilityProductKey>, Vec<ProbabilityProductKey>);

/// Borrow traversal keys; only the two canonical objective lists retain copies.
#[implements("FR-202-AC-51")]
fn rooted_members(
    graph: &CheckerGraph,
    failures: &[ProbabilityProductKey],
    admission: &mut ProbabilityKeyAdmission<'_, '_>,
) -> Result<ObjectiveMembers, ProbabilityDocumentError> {
    let mark = admission.storage_mark();
    let mut seen = BTreeSet::new();
    let mut pending = VecDeque::new();
    retain_root_member(&graph.initial, &mut seen, &mut pending, admission)?;
    while let Some(key) = pending.pop_front() {
        admission
            .work(1)
            .map_err(|filament_canonical::ReservationDenied| admission.denied())?;
        let state = graph
            .states
            .get(key)
            .ok_or(ProbabilityDocumentError::Malformed)?;
        admission
            .work(1)
            .map_err(|filament_canonical::ReservationDenied| admission.denied())?;
        for edge in state.choices.iter().flatten() {
            admission
                .work(1)
                .map_err(|filament_canonical::ReservationDenied| admission.denied())?;
            if !positive(&edge.probability) {
                retain_root_member(&edge.target, &mut seen, &mut pending, admission)?;
            }
        }
    }
    let mut targets = Vec::new();
    let mut explicit_failures = Vec::new();
    let mut kept = 0usize;
    for key in seen {
        admission
            .work(1)
            .map_err(|filament_canonical::ReservationDenied| admission.denied())?;
        let state = graph
            .states
            .get(key)
            .ok_or(ProbabilityDocumentError::Malformed)?;
        let rows = if state.terminal == Some(true) {
            Some(&mut targets)
        } else if failures.binary_search(key).is_ok() {
            Some(&mut explicit_failures)
        } else {
            None
        };
        if let Some(rows) = rows {
            let bytes = key
                .as_bytes()
                .len()
                .checked_add(std::mem::size_of::<ProbabilityProductKey>())
                .ok_or(ProbabilityDocumentError::KeySizeOverflow)?;
            crate::ProbabilityKeyAdmission::reserve(admission, bytes)
                .map_err(|filament_canonical::ReservationDenied| admission.denied())?;
            kept = kept
                .checked_add(bytes)
                .ok_or(ProbabilityDocumentError::KeySizeOverflow)?;
            rows.push(key.clone());
        }
    }
    drop(pending);
    admission.release_to(mark.retaining(kept));
    Ok((targets, explicit_failures))
}

#[implements("FR-202-AC-51")]
fn retain_root_member<'a>(
    key: &'a ProbabilityProductKey,
    seen: &mut BTreeSet<&'a ProbabilityProductKey>,
    pending: &mut VecDeque<&'a ProbabilityProductKey>,
    admission: &mut ProbabilityKeyAdmission<'_, '_>,
) -> Result<(), ProbabilityDocumentError> {
    if !seen.contains(key) {
        // Two borrowed keys and three tree links; the queue retains no model state.
        crate::ProbabilityKeyAdmission::reserve(admission, 5 * std::mem::size_of::<usize>())
            .map_err(|filament_canonical::ReservationDenied| admission.denied())?;
        seen.insert(key);
        pending.push_back(key);
    }
    Ok(())
}

/// Write a counterexample-role certificate over the base objective `base`
/// its caller derived: `base` supplies the identity, targets, event,
/// failures, reward and optimization, and the cyclic chain or MDP spelling
/// those members select; its values, ranking and policy are not read. The
/// checker compares the base with its own derivation; this grants no
/// acceptance.
#[implements("FR-203-AC-29")]
#[allow(clippy::too_many_arguments)]
pub(in crate::probability_certificate) fn write(
    base: &ProbabilityCertificateDocument,
    kind: SubsystemBoundKind,
    values: &[ExactProbabilityValue],
    ranking: Option<&[(ProbabilityProductKey, u64)]>,
    limits: ProbabilityDocumentLimits,
    cancel: &Cancel,
    work: Option<&ProbabilityCheck<'_>>,
) -> Result<Vec<u8>, ProbabilityDocumentError> {
    let own_bounds = ProbabilityBounds::new(&limits, cancel);
    ProbabilityCheck::within(work, &own_bounds, |meter| {
        let members = ProbabilityCertificateDocument {
            cyclic_dtmc: base.cyclic_dtmc,
            identity: base.identity.clone(),
            targets: base.targets.clone(),
            event: base.event,
            failures: base.failures.clone(),
            reward: base.reward.clone(),
            optimization: base.optimization,
            timed: base
                .timed
                .as_ref()
                .map(|timed| super::copy_timed_objective(timed, meter))
                .transpose()?,
            values: Vec::new(),
            ranking: Vec::new(),
            policy: None,
        };
        // The every-scheduler spelling is the one a base with neither the chain
        // flag nor a state event takes.
        let cyclic_mdp = !base.cyclic_dtmc && base.event.is_none() && base.timed.is_none();
        let written =
            writer::encode_fair_profile(&members, limits, cancel, cyclic_mdp, false, &[], &[])?;
        let mut written: Value =
            serde_json::from_slice(&written).map_err(|_| ProbabilityDocumentError::Malformed)?;
        let identity = written
            .get_mut("identity")
            .map(Value::take)
            .ok_or(ProbabilityDocumentError::Malformed)?;
        let base = written
            .get_mut("objective")
            .map(Value::take)
            .ok_or(ProbabilityDocumentError::Malformed)?;
        let mut rows = Vec::new();
        for row in values {
            poll(cancel)?;
            rows.push(json!({
                "state": URL_SAFE_NO_PAD.encode(row.state.as_bytes()),
                "value": {
                    "numerator": meter.integer_text(row.value.numerator())?.as_str().to_owned(),
                    "denominator": meter.integer_text(row.value.denominator())?.as_str().to_owned(),
                },
            }));
        }
        let mut document = serde_json::Map::new();
        document.insert("identity".into(), identity);
        document.insert(
            "objective".into(),
            json!({"profile": super::measure::bounds::PROFILE, "base": base}),
        );
        document.insert("kind".into(), Value::from(kind.as_str()));
        document.insert("values".into(), Value::Array(rows));
        if let Some(ranking) = ranking {
            let mut ranks = Vec::new();
            for (state, rank) in ranking {
                poll(cancel)?;
                ranks
                    .push(json!({"state": URL_SAFE_NO_PAD.encode(state.as_bytes()), "rank": rank}));
            }
            document.insert("ranking".into(), Value::Array(ranks));
        }
        let bytes = canonical(&Value::Object(document), limits.bytes)?;
        decode(&bytes, limits, cancel, meter)?;
        Ok(bytes)
    })
}

/// The outcome of checking a certificate in its counterexample role.
#[derive(Clone, Debug)]
pub(in crate::probability_certificate) enum SubsystemRefutationCheck {
    /// Every condition and the strict refutation comparison hold.
    Accepted,
    /// A certificate condition or the strict comparison failed.
    Rejected(ProbabilityCertificateRejection),
    /// The scheduler is missing, extra or names no choice of the rebuilt chain.
    SchedulerRefused,
}

/// Rebuild the workload- or scheduler-induced chain of an untimed unwindowed
/// `eventually`, `always`, `until` or expected-reward claim and check a
/// counterexample-role certificate over it. `scheduler` is the
/// counterexample's deterministic memoryless rows; it is empty under a
/// workload.
#[implements("FR-203-AC-32", "FR-202-AC-49")]
#[implements("FR-202-AC-51")]
#[allow(clippy::too_many_arguments)]
pub(in crate::probability_certificate) fn check(
    system: &ModelSystem<'_>,
    claims: &[CheckedProbabilisticClaim],
    item: &ObligationIdentity,
    bytes: &[u8],
    scheduler: &[(ProbabilityProductKey, crate::ProductAction)],
    witness_binding: Option<&ObjectReference>,
    witness_root: &ProbabilityProductKey,
    limits: ProbabilityDocumentLimits,
    cancel: &Cancel,
    work: Option<&ProbabilityCheck<'_>>,
) -> Result<SubsystemRefutationCheck, ProbabilityDocumentError> {
    let own_bounds = ProbabilityBounds::new(&limits, cancel);
    ProbabilityCheck::within(work, &own_bounds, |meter| {
        let mut storage = 0;
        let decoded = decode(bytes, limits, cancel, meter)?;
        if &decoded.identity != item {
            return Err(ProbabilityDocumentError::IdentityMismatch);
        }
        let subject = subject(SubjectInput {
            system,
            claims,
            item,
            witness_binding,
            witness_root,
            offered_base: &decoded.base,
            limits,
            cancel,
            meter,
            storage: &mut storage,
        })?;
        if subject.workload && !scheduler.is_empty() {
            return Ok(SubsystemRefutationCheck::SchedulerRefused);
        }
        let choices = if subject.workload {
            BTreeMap::new()
        } else {
            match scheduled_choices(
                system,
                &subject.graph,
                subject.reference.as_ref(),
                scheduler,
                (limits, cancel),
                (meter, &mut storage),
                None,
            )? {
                Some(choices) => choices,
                None => return Ok(SubsystemRefutationCheck::SchedulerRefused),
            }
        };
        let Some(induced) = induce(&subject, &choices, meter, cancel)? else {
            return Ok(SubsystemRefutationCheck::SchedulerRefused);
        };
        if !subject.fairness.is_empty() {
            match super::long_run::scheduler_is_fair(
                system,
                &subject.graph,
                subject.reference.as_ref(),
                scheduler,
                &subject.fairness,
                limits,
                cancel,
            )? {
                Some(true) => {}
                Some(false) => return Ok(SubsystemRefutationCheck::SchedulerRefused),
                None => return Ok(SubsystemRefutationCheck::SchedulerRefused),
            }
        }
        let reject = |rule, at: &ProbabilityProductKey| {
            Ok(SubsystemRefutationCheck::Rejected(
                ProbabilityCertificateRejection {
                    rule,
                    at: ProbabilityCertificateLocus::ProductState(at.clone()),
                },
            ))
        };
        let malformed = |member| {
            Ok(SubsystemRefutationCheck::Rejected(
                ProbabilityCertificateRejection {
                    rule: ProbabilityCertificateRule::Malformed,
                    at: ProbabilityCertificateLocus::Member(member),
                },
            ))
        };
        let expected = match (&subject.reward, &subject.bound) {
            (Some(_), Bound::AtMost(_)) | (None, _) => SubsystemBoundKind::Lower,
            (Some(_), Bound::AtLeast(_)) => SubsystemBoundKind::Upper,
        };
        if decoded.kind != expected {
            return malformed("kind");
        }
        let ranked = !(subject.reward.is_some() && expected == SubsystemBoundKind::Lower);
        if decoded.ranking.is_some() != ranked {
            return malformed("ranking");
        }
        if let Some(ranking) = &decoded.ranking {
            if ranking.keys().any(|key| !decoded.values.contains_key(key)) {
                return malformed("ranking");
            }
        }
        let graph = &subject.graph;
        if !decoded.values.contains_key(&graph.initial)
            || decoded.values.keys().any(|key| !induced.contains_key(key))
            || expected == SubsystemBoundKind::Upper && decoded.values.len() != induced.len()
        {
            return malformed("values");
        }
        let one = meter.integer(1)?;
        if subject.reward.is_none() {
            for value in decoded.values.values() {
                if meter.gt(value, &one)? {
                    return malformed("values");
                }
            }
        }
        let mut full = BTreeMap::new();
        for key in induced.keys() {
            super::super::reward::visit(cancel, meter)?;
            let value = match decoded.values.get(key) {
                Some(value) => meter.copy(value)?,
                None => meter.integer(0)?,
            };
            full.insert(key.clone(), value);
        }
        let ranks = decoded.ranking.as_ref();
        let control = super::super::reward::RewardControl::new(cancel);
        // The union whose reaching probability the lower certificate bounds,
        // derived and classified from the rebuilt chain alone: the rejecting
        // components against a `>=` bound, the accepting ones against `<=`.
        let union = if subject.reward.is_some() {
            None
        } else {
            Some(classified_union(
                graph,
                &induced,
                matches!(subject.bound, Bound::AtMost(_)),
                subject.undecided_accepts,
                meter,
                cancel,
            )?)
        };
        for (key, value) in &decoded.values {
            super::super::reward::visit(cancel, meter)?;
            let state = graph
                .states
                .get(key)
                .ok_or(ProbabilityDocumentError::Malformed)?;
            let choice = induced.get(key).copied().flatten();
            if union.as_ref().is_some_and(|union| union.contains(key)) {
                // A union state is an auxiliary target whose value is 1.
                if *value != one {
                    return reject(ProbabilityCertificateRule::InequalityFails, key);
                }
                continue;
            }
            if state.terminal == Some(true) || union.is_some() && state.terminal.is_some() {
                // A decided state outside the union, or the reward target: its
                // fixed value is 0 for the violating probability and for the
                // remaining reward.
                if expected == SubsystemBoundKind::Lower && !value.is_zero() {
                    return reject(ProbabilityCertificateRule::InequalityFails, key);
                }
                continue;
            }
            let Some(index) = choice else {
                // Terminal stutter: the reward accrues nothing and the state
                // never reaches the target, so only an upper bound is improper.
                if expected == SubsystemBoundKind::Upper {
                    return reject(ProbabilityCertificateRule::RankBroken, key);
                }
                continue;
            };
            let edges = state
                .choices
                .get(index)
                .ok_or(ProbabilityDocumentError::Malformed)?;
            let sum = action_sum(
                key,
                index,
                edges,
                &full,
                subject.reward.as_ref(),
                limits,
                cancel,
                meter,
                &control,
            )?;
            let holds = match expected {
                SubsystemBoundKind::Lower => meter.le(value, &sum)?,
                SubsystemBoundKind::Upper => meter.le(&sum, value)?,
            };
            if !holds {
                return reject(ProbabilityCertificateRule::InequalityFails, key);
            }
            if !ranked || expected == SubsystemBoundKind::Lower && value.is_zero() {
                continue;
            }
            let Some(rank) = ranks.and_then(|ranks| ranks.get(key)) else {
                return reject(ProbabilityCertificateRule::RankMissing, key);
            };
            let mut progress = false;
            for edge in edges {
                super::super::reward::visit(cancel, meter)?;
                let positive_target = expected == SubsystemBoundKind::Upper
                    || full.get(&edge.target).is_some_and(positive);
                if positive(&edge.probability)
                    && positive_target
                    && ranks
                        .and_then(|ranks| ranks.get(&edge.target))
                        .is_some_and(|next| next < rank)
                {
                    progress = true;
                    break;
                }
            }
            if !progress {
                return reject(ProbabilityCertificateRule::RankBroken, key);
            }
        }
        let initial = full
            .get(&graph.initial)
            .ok_or(ProbabilityDocumentError::Malformed)?;
        let threshold = match &subject.bound {
            Bound::AtLeast(threshold) | Bound::AtMost(threshold) => threshold,
        };
        check_scalar(threshold, limits)?;
        let refutes = match (&subject.reward, &subject.bound) {
            (None, Bound::AtLeast(threshold)) => meter.gt(initial, &meter.sub(&one, threshold)?)?,
            (Some(_), Bound::AtMost(threshold)) => meter.gt(initial, threshold)?,
            (Some(_), Bound::AtLeast(threshold)) => meter.lt(initial, threshold)?,
            (None, Bound::AtMost(threshold)) => meter.gt(initial, threshold)?,
        };
        if !refutes {
            return reject(ProbabilityCertificateRule::ThresholdMissed, &graph.initial);
        }
        poll(cancel)?;
        Ok(SubsystemRefutationCheck::Accepted)
    })
}

/// Root `graph` at the one initial state a witness names (FR-202): its chain,
/// scheduler walk and threshold comparison all start there, so no other
/// initial state's value can carry the refutation.
#[implements("FR-202-AC-49")]
#[implements("FR-202-AC-51")]
pub(super) fn root_at(
    graph: &mut CheckerGraph,
    root: &ProbabilityProductKey,
) -> Result<(), ProbabilityDocumentError> {
    if !graph.initial_states.contains(root) {
        return Err(ProbabilityDocumentError::Malformed);
    }
    graph.initial = root.clone();
    graph.initial_states = vec![root.clone()];
    Ok(())
}

/// The states the chain reaches from the initial state, each with its chosen
/// action, stopping at targets and terminal states. `None` when the scheduler
/// misses a reached choice state or names a state the chain does not reach.
fn induce(
    subject: &Subject,
    scheduler: &BTreeMap<ProbabilityProductKey, usize>,
    meter: &ProbabilityCheck<'_>,
    cancel: &Cancel,
) -> Result<Option<BTreeMap<ProbabilityProductKey, Option<usize>>>, ProbabilityDocumentError> {
    let graph = &subject.graph;
    let mut induced = BTreeMap::new();
    let mut pending = VecDeque::from([graph.initial.clone()]);
    induced.insert(graph.initial.clone(), None);
    while let Some(key) = pending.pop_front() {
        super::super::reward::visit(cancel, meter)?;
        let state = graph
            .states
            .get(&key)
            .ok_or(ProbabilityDocumentError::Malformed)?;
        if state.choices.is_empty() {
            continue;
        }
        let index = if subject.workload {
            if state.choices.len() != 1 {
                return Err(ProbabilityDocumentError::Unsupported);
            }
            0
        } else {
            match scheduler.get(&key) {
                Some(index) if *index < state.choices.len() => *index,
                _ => return Ok(None),
            }
        };
        induced.insert(key.clone(), Some(index));
        for edge in &state.choices[index] {
            super::super::reward::visit(cancel, meter)?;
            if positive(&edge.probability) && !induced.contains_key(&edge.target) {
                induced.insert(edge.target.clone(), None);
                pending.push_back(edge.target.clone());
            }
        }
    }
    if scheduler
        .keys()
        .any(|key| !matches!(induced.get(key), Some(Some(_))))
    {
        return Ok(None);
    }
    Ok(Some(induced))
}

/// The union of the induced chain's bottom strongly connected components
/// classified `accepting` (or rejecting). A stopped decided state and a
/// terminal state stutter. A component holding an accepting decided state
/// accepts, one holding a rejecting decided state rejects, and one with no
/// decided state accepts exactly when `undecided_accepts` (`always`).
fn classified_union(
    graph: &CheckerGraph,
    induced: &BTreeMap<ProbabilityProductKey, Option<usize>>,
    accepting: bool,
    undecided_accepts: bool,
    meter: &ProbabilityCheck<'_>,
    cancel: &Cancel,
) -> Result<BTreeSet<ProbabilityProductKey>, ProbabilityDocumentError> {
    let keys = induced.keys().collect::<Vec<_>>();
    let positions = keys
        .iter()
        .enumerate()
        .map(|(index, key)| (*key, index))
        .collect::<BTreeMap<_, _>>();
    let mut edges = vec![Vec::new(); keys.len()];
    let mut reverse = vec![Vec::new(); keys.len()];
    for (index, key) in keys.iter().enumerate() {
        super::super::reward::visit(cancel, meter)?;
        let state = graph
            .states
            .get(*key)
            .ok_or(ProbabilityDocumentError::Malformed)?;
        match induced.get(*key).copied().flatten() {
            None => {
                edges[index].push(index);
                reverse[index].push(index);
            }
            Some(choice) => {
                for edge in state
                    .choices
                    .get(choice)
                    .ok_or(ProbabilityDocumentError::Malformed)?
                {
                    super::super::reward::visit(cancel, meter)?;
                    if positive(&edge.probability) {
                        let next = *positions
                            .get(&edge.target)
                            .ok_or(ProbabilityDocumentError::Malformed)?;
                        edges[index].push(next);
                        reverse[next].push(index);
                    }
                }
            }
        }
    }
    let (_, components, bottom) = super::super::bottom_components(&edges, &reverse, &mut |_| {
        super::super::reward::visit(cancel, meter)
    })?;
    let mut union = BTreeSet::new();
    for (index, component) in components.iter().enumerate() {
        if !bottom[index] {
            continue;
        }
        // A decided state absorbs, so a bottom component holds at most one.
        let mut verdict = None;
        for state in component {
            super::super::reward::visit(cancel, meter)?;
            let terminal = graph
                .states
                .get(keys[*state])
                .ok_or(ProbabilityDocumentError::Malformed)?
                .terminal;
            if terminal.is_some() {
                verdict = terminal;
            }
        }
        if verdict.unwrap_or(undecided_accepts) == accepting {
            for state in component {
                super::super::reward::visit(cancel, meter)?;
                union.insert(keys[*state].clone());
            }
        }
    }
    Ok(union)
}

/// Admit any subsystem certificate a probabilistic counterexample may carry:
/// long-run, this role's value bounds, or FR-1043's mean evidence.
#[implements("FR-1042-AC-11", "FR-201-AC-81")]
#[implements("FR-875-AC-4")]
pub(in crate::probability_certificate) fn admit_subsystem(
    bytes: &[u8],
    limits: ProbabilityDocumentLimits,
    cancel: &Cancel,
) -> Result<(), ProbabilityDocumentError> {
    match profile_dispatch(bytes, limits, cancel)? {
        ProfileDispatch::LongRun => return super::long_run::admit(bytes, limits, cancel),
        ProfileDispatch::ResetLongRun => {
            return super::reset_long_run::read_reset_long_run_probability_certificate(
                bytes, limits, cancel,
            )
            .map(|_| ());
        }
        ProfileDispatch::GeneralLongRun => {
            return super::general_long_run::read_general_long_run_probability_certificate(
                bytes, limits, cancel,
            )
            .map(|_| ());
        }
        // A time-window fraction's subsystem is its timed-product document,
        // exact or a bound of it.
        ProfileDispatch::Timed => {
            let wrapped = super::value_bounds::unwrap(bytes, limits, cancel)?;
            let exact = wrapped
                .as_ref()
                .map_or(bytes, |wrapped| wrapped.exact.as_slice());
            return super::read_probability_certificate(exact, limits, cancel).map(|_| ());
        }
        ProfileDispatch::OnEachWindow => {
            return super::instances::admit_on_each_window_subsystem(bytes, limits, cancel);
        }
        ProfileDispatch::OnEach => {
            return super::instances::admit_on_each_optimum_subsystem(bytes, limits, cancel);
        }
        _ => {}
    }
    if super::measure::bounds::is_bound(bytes)? && owns(bytes)? {
        return admit(bytes, limits, cancel);
    }
    super::measure::bounds::admit_subsystem(bytes, limits, cancel)
}

/// Resolve each scheduler row to its chosen action's index, walking only the
/// chain the rows induce from the initial state under the document's own
/// meter and storage. `None` when a row is not an enabled identity choice at
/// a state the walk reaches, a reached choice state has no row, or a row
/// names a state the walk never reaches.
#[implements("FR-202-AC-49")]
pub(super) fn scheduled_choices(
    system: &ModelSystem<'_>,
    graph: &CheckerGraph,
    reference: Option<&ObjectReference>,
    rows: &[(ProbabilityProductKey, crate::ProductAction)],
    (limits, cancel): (ProbabilityDocumentLimits, &Cancel),
    (meter, storage): (&ProbabilityCheck<'_>, &mut u64),
    mut enabled: Option<
        &mut BTreeMap<ProbabilityProductKey, Vec<fsl_eval::simulation::model::ScheduledIdentity>>,
    >,
) -> Result<Option<BTreeMap<ProbabilityProductKey, usize>>, ProbabilityDocumentError> {
    let identity = filament_semantic_value::identity_limits::IdentityLimits::default();
    let mut wanted = BTreeMap::new();
    for (key, action) in rows {
        super::super::reward::visit(cancel, meter)?;
        let crate::ProductAction::Identity(schedule) = action else {
            return Ok(None);
        };
        if wanted
            .last_key_value()
            .is_some_and(|(last, _)| *last >= key)
        {
            return Ok(None);
        }
        wanted.insert(key, schedule);
    }
    let key_of = |state: &ModelSimState,
                  meter: &ProbabilityCheck<'_>,
                  storage: &mut u64|
     -> Result<ProbabilityProductKey, ProbabilityDocumentError> {
        let mut admission =
            ProbabilityKeyAdmission::new(meter, storage, limits.storage_bytes, cancel);
        let encoded = (|| {
            let bytes =
                system.state_key_bytes_with_budget(state, identity, &admission.meter().ctx())?;
            model_product_key_with_budget(reference, &bytes, identity, &admission.meter().ctx())
        })();
        encoded.map_err(|error| admission.refusal(error))
    };
    let initials = system.try_initial(&mut meter.ctx_mut())?;
    if initials.is_empty() {
        return Err(ExactProbabilityGraphError::NoInitialState.into());
    }
    let mut chosen = BTreeMap::new();
    let mut seen = BTreeSet::new();
    let mut pending = VecDeque::new();
    for initial in initials {
        let root = key_of(&initial, meter, storage)?;
        if graph.initial_states.contains(&root) && seen.insert(root.clone()) {
            pending.push_back((root, initial));
        }
    }
    while let Some((key, state)) = pending.pop_front() {
        super::super::reward::visit(cancel, meter)?;
        let checked = graph
            .states
            .get(&key)
            .ok_or(ProbabilityDocumentError::Malformed)?;
        if checked.choices.is_empty() {
            continue;
        }
        let Some(schedule) = wanted.get(&key) else {
            return Ok(None);
        };
        let actions = {
            let mut admission =
                ProbabilityKeyAdmission::new(meter, storage, limits.storage_bytes, cancel);
            system
                .actions_with_budget(&state, identity, &mut admission.meter().ctx_mut())
                .map_err(|error| admission.expansion_refusal(error))?
                .map_err(|_| {
                    ProbabilityDocumentError::Build(Box::new(
                        crate::ExactProbBuildIssue::UndecidedSuccessor,
                    ))
                })?
        };
        if let Some(enabled) = enabled.as_mut() {
            // Every enabled identity at the state, in action order, so a
            // fairness check can read what a scheduler left untaken.
            enabled.insert(key.clone(), copy_identities(&actions, meter)?);
        }
        let mut index = None;
        for (position, action) in actions.iter().enumerate() {
            super::super::reward::visit(cancel, meter)?;
            if crate::Schedule::of(system, &action.identity).as_ref() == Ok(*schedule) {
                index = Some(position);
                break;
            }
        }
        let Some(index) = index else {
            return Ok(None);
        };
        for draw in &actions[index].draws {
            super::super::reward::visit(cancel, meter)?;
            if draw.probability.is_zero() {
                continue;
            }
            let [(_, post)] = draw.successors.as_slice() else {
                return Err(ProbabilityDocumentError::Unsupported);
            };
            let next = key_of(post, meter, storage)?;
            if seen.insert(next.clone()) {
                pending.push_back((next, post.clone()));
            }
        }
        chosen.insert(key, index);
    }
    if wanted.keys().any(|key| !chosen.contains_key(*key)) {
        return Ok(None);
    }
    Ok(Some(chosen))
}

/// Resolve all positive alternatives of a randomized scheduler and walk their
/// union of successors. The returned action indices are independently tied to
/// the admitted transition relation, not to the producer's action order.
#[implements("FR-202-AC-49")]
pub(super) fn randomized_scheduled_choices(
    system: &ModelSystem<'_>,
    evidence: ScheduleEvidence<'_>,
    limits: ProbabilityDocumentLimits,
    cancel: &Cancel,
    meter: &ProbabilityCheck<'_>,
    storage: &mut u64,
    mut enabled: Option<
        &mut BTreeMap<ProbabilityProductKey, Vec<fsl_eval::simulation::model::ScheduledIdentity>>,
    >,
) -> Result<Option<RandomizedSchedule>, ProbabilityDocumentError> {
    let ScheduleEvidence {
        graph,
        reference,
        rows,
    } = evidence;
    let identity = filament_semantic_value::identity_limits::IdentityLimits::default();
    let mut wanted = BTreeMap::new();
    for (key, distribution) in rows {
        super::super::reward::visit(cancel, meter)?;
        if distribution.is_empty()
            || distribution
                .iter()
                .any(|(_, probability)| !positive(probability))
            || !unit_mass(
                distribution.iter().map(|(_, probability)| probability),
                meter,
            )?
            || distribution.iter().enumerate().any(|(index, (action, _))| {
                distribution[..index].iter().any(|(seen, _)| seen == action)
            })
            || wanted
                .last_key_value()
                .is_some_and(|(last, _)| *last >= *key)
        {
            return Ok(None);
        }
        let mut schedules = Vec::with_capacity(distribution.len());
        for (action, probability) in distribution {
            let crate::ProductAction::Identity(schedule) = action else {
                return Ok(None);
            };
            schedules.push((schedule, meter.copy(probability)?));
        }
        wanted.insert(key.clone(), schedules);
    }
    let key_of = |state: &ModelSimState,
                  meter: &ProbabilityCheck<'_>,
                  storage: &mut u64|
     -> Result<ProbabilityProductKey, ProbabilityDocumentError> {
        let mut admission =
            ProbabilityKeyAdmission::new(meter, storage, limits.storage_bytes, cancel);
        let encoded = (|| {
            let bytes =
                system.state_key_bytes_with_budget(state, identity, &admission.meter().ctx())?;
            model_product_key_with_budget(reference, &bytes, identity, &admission.meter().ctx())
        })();
        encoded.map_err(|error| admission.refusal(error))
    };
    let initials = system.try_initial(&mut meter.ctx_mut())?;
    if initials.is_empty() {
        return Err(ExactProbabilityGraphError::NoInitialState.into());
    }
    let mut chosen = BTreeMap::new();
    let mut seen = BTreeSet::new();
    let mut pending = VecDeque::new();
    for initial in initials {
        let root = key_of(&initial, meter, storage)?;
        if graph.initial_states.contains(&root) && seen.insert(root.clone()) {
            pending.push_back((root, initial));
        }
    }
    while let Some((key, state)) = pending.pop_front() {
        super::super::reward::visit(cancel, meter)?;
        let checked = graph
            .states
            .get(&key)
            .ok_or(ProbabilityDocumentError::Malformed)?;
        if checked.choices.is_empty() {
            continue;
        }
        let Some(distribution) = wanted.get(&key) else {
            return Ok(None);
        };
        let actions = {
            let mut admission =
                ProbabilityKeyAdmission::new(meter, storage, limits.storage_bytes, cancel);
            system
                .actions_with_budget(&state, identity, &mut admission.meter().ctx_mut())
                .map_err(|error| admission.expansion_refusal(error))?
                .map_err(|_| {
                    ProbabilityDocumentError::Build(Box::new(
                        crate::ExactProbBuildIssue::UndecidedSuccessor,
                    ))
                })?
        };
        if let Some(enabled) = enabled.as_mut() {
            enabled.insert(key.clone(), copy_identities(&actions, meter)?);
        }
        let mut selected = Vec::with_capacity(distribution.len());
        for (schedule, probability) in distribution {
            let mut index = None;
            for (position, action) in actions.iter().enumerate() {
                super::super::reward::visit(cancel, meter)?;
                if crate::Schedule::of(system, &action.identity).as_ref() == Ok(*schedule) {
                    index = Some(position);
                    break;
                }
            }
            let Some(index) = index else { return Ok(None) };
            for draw in &actions[index].draws {
                super::super::reward::visit(cancel, meter)?;
                if !positive(&draw.probability) {
                    continue;
                }
                let [(_, post)] = draw.successors.as_slice() else {
                    return Err(ProbabilityDocumentError::Unsupported);
                };
                let next = key_of(post, meter, storage)?;
                if seen.insert(next.clone()) {
                    pending.push_back((next, post.clone()));
                }
            }
            selected.push((index, meter.copy(probability)?));
        }
        chosen.insert(key, selected);
    }
    if wanted.keys().any(|key| !chosen.contains_key(key)) {
        return Ok(None);
    }
    Ok(Some(chosen))
}

/// The canonical schedule of every enabled action at every state the actions
/// of the graph reach, in action order: what a policy row's choice names.
/// States with no action (a terminal stutter) have no entry.
pub(super) fn enabled_schedules(
    system: &ModelSystem<'_>,
    graph: &CheckerGraph,
    reference: Option<&ObjectReference>,
    limits: ProbabilityDocumentLimits,
    cancel: &Cancel,
    meter: &ProbabilityCheck<'_>,
    storage: &mut u64,
) -> Result<BTreeMap<ProbabilityProductKey, Vec<crate::Schedule>>, ProbabilityDocumentError> {
    let identity = filament_semantic_value::identity_limits::IdentityLimits::default();
    let key_of = |state: &ModelSimState,
                  meter: &ProbabilityCheck<'_>,
                  storage: &mut u64|
     -> Result<ProbabilityProductKey, ProbabilityDocumentError> {
        let mut admission =
            ProbabilityKeyAdmission::new(meter, storage, limits.storage_bytes, cancel);
        let encoded = (|| {
            let bytes =
                system.state_key_bytes_with_budget(state, identity, &admission.meter().ctx())?;
            model_product_key_with_budget(reference, &bytes, identity, &admission.meter().ctx())
        })();
        encoded.map_err(|error| admission.refusal(error))
    };
    let initials = system.try_initial(&mut meter.ctx_mut())?;
    if initials.is_empty() {
        return Err(ExactProbabilityGraphError::NoInitialState.into());
    }
    let mut schedules = BTreeMap::new();
    let mut seen = BTreeSet::new();
    let mut pending = VecDeque::new();
    for initial in initials {
        let root = key_of(&initial, meter, storage)?;
        if seen.insert(root.clone()) {
            pending.push_back((root, initial));
        }
    }
    while let Some((key, state)) = pending.pop_front() {
        super::super::reward::visit(cancel, meter)?;
        let checked = graph
            .states
            .get(&key)
            .ok_or(ProbabilityDocumentError::Malformed)?;
        if checked.choices.is_empty() {
            continue;
        }
        let actions = {
            let mut admission =
                ProbabilityKeyAdmission::new(meter, storage, limits.storage_bytes, cancel);
            system
                .actions_with_budget(&state, identity, &mut admission.meter().ctx_mut())
                .map_err(|error| admission.expansion_refusal(error))?
                .map_err(|_| {
                    ProbabilityDocumentError::Build(Box::new(
                        crate::ExactProbBuildIssue::UndecidedSuccessor,
                    ))
                })?
        };
        let mut row = Vec::with_capacity(actions.len());
        for action in &actions {
            super::super::reward::visit(cancel, meter)?;
            row.push(
                crate::Schedule::of(system, &action.identity)
                    .map_err(|_| ProbabilityDocumentError::Unsupported)?,
            );
            for draw in &action.draws {
                super::super::reward::visit(cancel, meter)?;
                if draw.probability.is_zero() {
                    continue;
                }
                let [(_, post)] = draw.successors.as_slice() else {
                    return Err(ProbabilityDocumentError::Unsupported);
                };
                let next = key_of(post, meter, storage)?;
                if seen.insert(next.clone()) {
                    pending.push_back((next, post.clone()));
                }
            }
        }
        schedules.insert(key, row);
    }
    Ok(schedules)
}

/// Compare already source-checked exact values at an original native initial
/// state. Both dense long-run families retain this one strict-refutation owner.
#[implements("FR-921-AC-24", "FR-921-AC-28", "FR-921-AC-29", "FR-921-AC-33")]
pub(super) fn replay_exact_initial_value<'a>(
    system: &ModelSystem<'_>,
    witness: &crate::ProbabilisticCounterexample,
    roots: impl Iterator<
        Item = (
            &'a ProbabilityProductKey,
            &'a Option<ObjectReference>,
            Option<&'a ModelSimState>,
        ),
    >,
    values: &[ExactProbabilityValue],
    bound: &Bound,
    cx: &mut super::reset_long_run::ScaleAdmission<'_, '_>,
) -> Result<crate::ProbabilityWitnessReplay, crate::ProbabilityWitnessError> {
    let super::reset_long_run::ScaleAdmission {
        limits,
        cancel,
        meter,
        storage,
    } = cx;
    let mut actual = false;
    for (key, binding, initial) in roots {
        super::timed::charge_work(meter, cancel, 1)?;
        if key != &witness.initial_key || binding != &witness.binding {
            continue;
        }
        let initial = initial.ok_or(ProbabilityDocumentError::Malformed)?;
        if initial.anchor() != witness.initial.anchor()
            || initial.reached_by() != witness.initial.reached_by()
        {
            continue;
        }
        let mut admission =
            crate::ProbabilityKeyAdmission::new(meter, storage, limits.storage_bytes, cancel);
        let identity = filament_semantic_value::identity_limits::IdentityLimits::default();
        let left = system
            .state_key_bytes_with_budget(initial, identity, &admission.meter().ctx())
            .map_err(|error| admission.refusal(error))?;
        let right = system
            .state_key_bytes_with_budget(&witness.initial, identity, &admission.meter().ctx())
            .map_err(|error| admission.refusal(error))?;
        if left == right {
            actual = true;
            break;
        }
    }
    if !actual {
        return Err(crate::ProbabilityWitnessError::Refused);
    }
    let value = values
        .iter()
        .find(|row| row.state == witness.initial_key)
        .ok_or(ProbabilityDocumentError::MalformedMember("values"))?;
    let refutes = match bound {
        Bound::AtLeast(threshold) => meter.lt(&value.value, threshold)?,
        Bound::AtMost(threshold) => meter.gt(&value.value, threshold)?,
    };
    super::poll(cancel)?;
    Ok(if refutes {
        crate::ProbabilityWitnessReplay::Reproduced(Box::new(
            crate::ReproducedProbabilityWitness::reproduced(
                super::super::witness::copy_evidence(witness, system, meter)?,
                meter.integer(1)?,
            ),
        ))
    } else {
        crate::ProbabilityWitnessReplay::Parity
    })
}

#[cfg(test)]
mod tests {
    use super::*;
    use filament_exact::CancelCause;
    use ix_trace_rs::trace;

    fn key(index: usize) -> ProbabilityProductKey {
        let mut model: Value = serde_json::from_slice(super::super::tests::model_bytes(0)).unwrap();
        model["semantic"]["entries"][0]["value"]["entries"][0]["value"]["fields"][1]["value"]
            ["value"] = Value::String(index.to_string());
        model_state_product_key(None, &serde_json::to_vec(&model).unwrap()).unwrap()
    }

    fn graph() -> CheckerGraph {
        let edge = |to, probability| ProbabilityEdge {
            target: key(to),
            probability: if to == 1 {
                Rational::new(1_i64.into(), 2_i64.into()).unwrap()
            } else {
                rational(probability)
            },
        };
        CheckerGraph {
            initial: key(0),
            initial_states: vec![key(0), key(4)],
            states: BTreeMap::from([
                (
                    key(0),
                    CheckerState {
                        terminal: None,
                        choices: vec![vec![edge(1, 1), edge(1, 1)], vec![edge(2, 1), edge(3, 0)]],
                    },
                ),
                (
                    key(1),
                    CheckerState {
                        terminal: Some(true),
                        choices: Vec::new(),
                    },
                ),
                (
                    key(2),
                    CheckerState {
                        terminal: Some(false),
                        choices: Vec::new(),
                    },
                ),
                (
                    key(3),
                    CheckerState {
                        terminal: Some(true),
                        choices: Vec::new(),
                    },
                ),
                (
                    key(4),
                    CheckerState {
                        terminal: Some(true),
                        choices: Vec::new(),
                    },
                ),
            ]),
            scheduler_actions: Default::default(),
            actions_by_state: None,
        }
    }

    #[trace("FR-202-AC-51")]
    #[test]
    fn a_rooted_base_rejects_only_other_root_objective_members() {
        let mut graph = graph();
        let original_states = graph.states.clone();
        let limits = super::super::tests::limits();
        let mut base = super::super::tests::document();
        base.event = Some(ProbabilityStateEvent::Until);
        base.targets = vec![key(1)];
        base.failures = vec![key(2)];
        let offered = |base: &ProbabilityCertificateDocument| {
            let bytes =
                writer::encode_fair_profile(base, limits, &Cancel::new(), false, false, &[], &[])
                    .unwrap();
            serde_json::from_slice::<Value>(&bytes).unwrap()["objective"].clone()
        };
        let genuine = offered(&base);
        let mut other = base.clone();
        other.targets.push(key(4));
        let forgery = offered(&other);
        for (objective, accepts) in [(genuine, true), (forgery, false)] {
            let cancel = Cancel::new();
            let own_bounds = ProbabilityBounds::new(&limits, &cancel);
            let own_check = ProbabilityCheck::start(&own_bounds);
            let meter = &own_check;
            let mut storage = 0;
            let mut admission =
                ProbabilityKeyAdmission::new(meter, &mut storage, limits.storage_bytes, &cancel);
            let checked = admit_rooted_base(
                &mut graph,
                &key(0),
                base.clone(),
                &objective,
                limits,
                &mut admission,
            );
            if accepts {
                assert!(checked.is_ok(), "{checked:?}");
            } else {
                assert!(
                    matches!(checked, Err(ProbabilityDocumentError::ObjectiveMismatch)),
                    "{checked:?}"
                );
            }
        }
        assert_eq!(
            graph.states.keys().collect::<Vec<_>>(),
            original_states.keys().collect::<Vec<_>>()
        );
        assert_eq!(graph.initial_states, vec![key(0)]);
        assert!(matches!(
            root_at(&mut graph, &key(2)),
            Err(ProbabilityDocumentError::Malformed)
        ));
    }

    #[trace("FR-202-AC-51")]
    #[test]
    fn rooted_members_pay_exact_storage_without_duplicate_or_zero_support() {
        let graph = graph();
        let mut limits = super::super::tests::limits();
        let rows = key(1).as_bytes().len()
            + key(2).as_bytes().len()
            + 2 * std::mem::size_of::<ProbabilityProductKey>();
        let peak = 7 + 3 * 5 * std::mem::size_of::<usize>() + rows;
        limits.storage_bytes = u64::try_from(peak).unwrap();
        for short in [None, Some("storage")] {
            let mut bounded = limits;
            if short == Some("storage") {
                bounded.storage_bytes -= 1;
            }
            let cancel = Cancel::new();
            let own_bounds = ProbabilityBounds::new(&bounded, &cancel);
            let own_check = ProbabilityCheck::start(&own_bounds);
            let meter = &own_check;
            let mut storage = 7;
            let mut admission =
                ProbabilityKeyAdmission::new(meter, &mut storage, bounded.storage_bytes, &cancel);
            let result = rooted_members(&graph, &[key(2)], &mut admission);
            match short {
                None => {
                    assert_eq!(result.unwrap(), (vec![key(1)], vec![key(2)]));
                    assert_eq!(
                        storage,
                        u64::try_from(7 + rows).unwrap(),
                        "only scratch is released"
                    );
                }
                Some("storage") => assert!(
                    matches!(result, Err(ProbabilityDocumentError::Limit { limit: ProbabilityDocumentLimit::StorageBytes, bound, actual }) if bound == limits.storage_bytes - 1 && actual == limits.storage_bytes)
                ),
                _ => unreachable!(),
            }
        }
    }

    #[trace("FR-202-AC-51")]
    #[test]
    fn root_membership_preserves_cancellation_during_the_original_pass() {
        use std::sync::{
            atomic::{AtomicUsize, Ordering},
            Arc, OnceLock,
        };
        for cause in [CancelCause::Requested, CancelCause::Deadline] {
            let slot = Arc::new(OnceLock::<Cancel>::new());
            let weak = Arc::downgrade(&slot);
            let polls = Arc::new(AtomicUsize::new(0));
            let observed = Arc::clone(&polls);
            let cancel = Cancel::observing(move || {
                if observed.fetch_add(1, Ordering::Relaxed) + 1 == 8 {
                    weak.upgrade().unwrap().get().unwrap().cancel(cause);
                }
            });
            slot.set(cancel.clone()).unwrap();
            let limits = super::super::tests::limits();
            let own_bounds = ProbabilityBounds::new(&limits, &cancel);
            let own_check = ProbabilityCheck::start(&own_bounds);
            let meter = &own_check;
            let mut storage = 7;
            let mut admission =
                ProbabilityKeyAdmission::new(meter, &mut storage, limits.storage_bytes, &cancel);
            let result = rooted_members(&graph(), &[key(2)], &mut admission);
            assert!(
                matches!(result, Err(ProbabilityDocumentError::Cancelled(actual)) if actual == cause),
                "{result:?}"
            );
            assert_eq!(polls.load(Ordering::Relaxed), 8);
            assert!(storage >= 7, "original storage is never reset");
        }
    }
}
