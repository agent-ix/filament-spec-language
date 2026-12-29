// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-201 exact-value certificate types and the independent Bellman checker
//! core. The bounded graph adapter below enumerates a checker-owned model
//! graph through `fsl-eval::ModelSystem`; it does not consume analyzer output.

pub(crate) use crate::proof_result::certificate_refusals::ExactProbabilityGraphError;
pub(crate) use crate::proof_result::claim_forms::ProbabilityBoundSide;
use filament_checked::model::probabilistic::Bound;
use filament_checked::model::task::Workload;
#[cfg(test)]
use filament_exact::CancelCause;
use filament_exact::{Cancel, Integer, Rational};
pub(crate) use fsl_replay_base::probability_certificate::document::vocabulary::ProbabilityDocumentLimits;
use fsl_replay_base::probability_certificate::vocabulary::DigitalTailExt as _;
use std::cmp::Ordering;
use std::collections::VecDeque;
use std::collections::{BTreeMap, BTreeSet};

use filament_checked::model::probabilistic::CheckedProbabilisticClaim;
use filament_checked::model::probabilistic::ProbForm;
use filament_checked::model::probabilistic::ProbScheduler;
use filament_checked::model::probabilistic::ReachTarget;
use filament_checked::model::state_graph::StatePredicate;
use filament_exact::ObjectReference;
use fsl_eval::model_subject::ModelInstance;
use fsl_eval::simulation::model::{ModelSimState, ModelSystem};
use fsl_eval::simulation::{InitialStream, TransitionSystem};
use serde_json::{json, Value};

use fsl_package_base::ObligationIdentity;
use ix_trace_rs::implements;

use crate::certificate::scc::{ComponentPass, ComponentVisit};

/// Whether `claims` is the source claim list `system` was built from, and
/// names exactly the evaluator claims it admitted: the same claim records, by
/// identity, since a checked claim has no value equality. An equal list checked
/// separately is another list.
#[implements("FR-1051-AC-24")]
pub(crate) fn claims_match_evaluator(
    system: &ModelSystem<'_>,
    claims: &[CheckedProbabilisticClaim],
) -> bool {
    let input = system.input();
    let built_from = input
        .source_probabilistic
        .is_some_and(|source| std::ptr::eq(source.claims(), claims));
    let evaluator_claims = input.probabilistic.claims();
    built_from
        && evaluator_claims.len() == claims.len()
        && evaluator_claims
            .iter()
            .zip(claims)
            .all(|(evaluator, source)| std::ptr::eq(evaluator, source))
}

mod bounded;
mod check;
pub use check::{ProbabilityBounds, ProbabilityCheck, MAX_STATE_EDGE_VISITS};
mod bounded_monitor;
mod initial_roots;
mod key_admission;
pub use key_admission::ProbabilityKeyAdmission;
mod cyclic;
pub mod document;
mod reward;
#[cfg(feature = "test-support")]
pub use reward::RewardProbabilityPhase;
mod cyclic_state;
mod state_predicate;
pub(crate) use bounded::probabilistic_formula_monitor_context;
mod source;
mod subject;
pub(crate) use document::instances::{
    replay_on_each_witness, replay_on_each_witness_with_work_scope,
};
pub(crate) use document::ModelKeyScope;
pub use document::*;
pub use source::*;
#[cfg(feature = "test-support")]
pub use subject::PhaseProbe;
pub use subject::{ProbabilityCheckSubject, ProbabilitySubjectInput};
pub mod witness;
pub use self::vocabulary::{
    ActivationPhase, DigitalClockKey, DigitalDeadlineKey, DigitalProductKeyInput, DigitalTail,
};
use fsl_replay_base::probability_certificate::monitor_member;
use fsl_replay_base::probability_certificate::vocabulary;
pub use monitor_member::MonitorMember;
pub use witness::*;
mod region_key;
mod timed_axes;
pub use region_key::{ClaimClock, ClockPlace, Corner, NativeRegionKey, RegionClock, RegionKey};
mod timed_chain;
pub use timed_chain::{
    ChainRefusal, ReproducedTimedChain, TimedChain, TimedChainBranch, TimedChainState,
};

pub use crate::exact_probabilistic::{
    ProbabilityCertificateLocus, ProbabilityCertificateRejection, ProbabilityCertificateRule,
};
pub use crate::product_action::ProbabilityProductKey;
pub(crate) use fsl_replay_base::probability_certificate_data::{
    ExactProbabilityCertificate, ExactProbabilityValue, ProbabilityCertificatePart,
};

/// Encode the FR-196 canonical ProductKey for one admitted digital state.
///
/// `discrete` is the complete non-clock simulation-state form and `unit` is
/// FR-196's closed time-unit form. Clock identities are canonical three-part
/// tuples; the encoder orders them by their complete JCS bytes. The numeric
/// fields use decimal strings in the key so values are not rounded through
/// JSON numbers.
///
/// The JSON forms supplied for `binding`, `discrete`, `unit`, `monitor`,
/// `accumulator` and `pending` must already have been derived from the checked
/// subject and claim. This routine owns only their canonical representation;
/// contextual admission and derivation remain the caller's responsibility.
#[implements("FR-196-AC-6")]
pub fn digital_probability_product_key(
    input: DigitalProductKeyInput,
) -> Result<ProbabilityProductKey, ExactProbabilityGraphError> {
    let product = digital_product_members(input, None).map_err(|error| match error {
        DigitalProductMembersError::Shape(error) => error,
        DigitalProductMembersError::Admission(_) => ExactProbabilityGraphError::ExpansionRefused,
    })?;
    let key = canonical_json(&product).map(ProbabilityProductKey::from_canonical_bytes);
    filament_canonical::drop_value(product);
    key
}

/// The unchanged legacy member construction, shared by native codec entries.
#[implements("FR-920-AC-15")]
pub(crate) fn digital_product_members(
    input: DigitalProductKeyInput,
    scope: Option<&document::ModelKeyScope<'_>>,
) -> Result<Value, DigitalProductMembersError> {
    let DigitalProductKeyInput {
        binding,
        discrete,
        unit,
        scale,
        clocks,
        deadline,
        tail,
        monitor,
        accumulator,
        pending,
        elapsed,
        window,
    } = input;
    let claim_clocks = usize::from(deadline.is_some())
        + usize::from(elapsed.is_some())
        + usize::from(window.is_some());
    if scale == 0 || claim_clocks > 1 {
        return Err(DigitalProductMembersError::Shape(
            ExactProbabilityGraphError::InvalidDigitalKey,
        ));
    }

    let mut keyed_clocks = digital_members_vector(scope, clocks.len())?;
    for clock in clocks {
        if clock
            .identity
            .as_array()
            .is_none_or(|parts| parts.len() != 3)
            || clock.value > clock.cap
        {
            return Err(DigitalProductMembersError::Shape(
                ExactProbabilityGraphError::InvalidDigitalKey,
            ));
        }
        let identity_bytes = match scope {
            Some(scope) => scope
                .encode(&clock.identity)
                .map_err(DigitalProductMembersError::Admission)?,
            None => canonical_json(&clock.identity).map_err(DigitalProductMembersError::Shape)?,
        };
        keyed_clocks.push((identity_bytes, clock.identity, clock.value, clock.cap));
    }
    if let Some(scope) = scope {
        for right in 1..keyed_clocks.len() {
            let mut at = right;
            while at > 0 {
                if !scope
                    .compare(&keyed_clocks[at - 1].0, &keyed_clocks[at].0)
                    .map_err(DigitalProductMembersError::Admission)?
                    .is_gt()
                {
                    break;
                }
                keyed_clocks.swap(at - 1, at);
                at -= 1;
            }
        }
    } else {
        keyed_clocks.sort_by(|left, right| left.0.cmp(&right.0));
    }
    for pair in keyed_clocks.windows(2) {
        let duplicate = match scope {
            Some(scope) => scope
                .compare(&pair[0].0, &pair[1].0)
                .map_err(DigitalProductMembersError::Admission)?
                .is_eq(),
            None => pair[0].0 == pair[1].0,
        };
        if duplicate {
            return Err(DigitalProductMembersError::Shape(
                ExactProbabilityGraphError::InvalidDigitalKey,
            ));
        }
    }
    let mut clocks = digital_members_vector(scope, keyed_clocks.len())?;
    for (_, identity, value, cap) in keyed_clocks {
        clocks.push(digital_members_array(
            scope,
            [
                identity,
                digital_members_count(scope, value)?,
                digital_members_count(scope, cap)?,
            ],
        )?);
    }

    let deadline = match deadline {
        Some(DigitalDeadlineKey { limit, elapsed })
            if limit.checked_add(1).is_some_and(|cap| elapsed <= cap) =>
        {
            digital_members_array(
                scope,
                [
                    digital_members_text(scope, "deadline")?,
                    digital_members_count(scope, limit)?,
                    digital_members_count(scope, elapsed)?,
                ],
            )?
        }
        Some(_) => {
            return Err(DigitalProductMembersError::Shape(
                ExactProbabilityGraphError::InvalidDigitalKey,
            ))
        }
        None => match elapsed {
            // FR-920: the measure's elapsed clock, `null` before activation
            // and capped at the window plus one.
            Some((limit, value))
                if value
                    .is_none_or(|value| limit.checked_add(1).is_some_and(|cap| value <= cap)) =>
            {
                digital_members_array(
                    scope,
                    [
                        digital_members_text(scope, "elapsed")?,
                        digital_members_count(scope, limit)?,
                        value
                            .map(|value| digital_members_count(scope, value))
                            .transpose()?
                            .unwrap_or(Value::Null),
                    ],
                )?
            }
            Some(_) => {
                return Err(DigitalProductMembersError::Shape(
                    ExactProbabilityGraphError::InvalidDigitalKey,
                ))
            }
            None => match window {
                // FR-920: the window clock, capped at the horizon plus one.
                Some((horizon, clock))
                    if horizon.checked_add(1).is_some_and(|cap| clock <= cap) =>
                {
                    digital_members_array(
                        scope,
                        [
                            digital_members_text(scope, "window")?,
                            digital_members_count(scope, horizon)?,
                            digital_members_count(scope, clock)?,
                        ],
                    )?
                }
                Some(_) => {
                    return Err(DigitalProductMembersError::Shape(
                        ExactProbabilityGraphError::InvalidDigitalKey,
                    ))
                }
                None => Value::Null,
            },
        },
    };
    let model = digital_members_array(
        scope,
        [
            digital_members_text(scope, "filament.simulation.state-key/v1")?,
            digital_members_array(
                scope,
                [
                    digital_members_text(scope, "digital")?,
                    discrete,
                    unit,
                    digital_members_count(scope, scale)?,
                    Value::Array(clocks),
                    deadline,
                    digital_members_text(scope, tail.tag())?,
                ],
            )?,
        ],
    )?;
    let product = digital_members_array(
        scope,
        [
            digital_members_text(scope, "filament.probability-product-key/v1")?,
            binding.unwrap_or(Value::Null),
            Value::Null,
            Value::Null,
            model,
            monitor.map_or(Value::Null, MonitorMember::into_value),
            accumulator.unwrap_or(Value::Null),
            pending.unwrap_or(Value::Null),
        ],
    )?;
    Ok(product)
}

pub(crate) enum DigitalProductMembersError {
    Shape(ExactProbabilityGraphError),
    Admission(fsl_eval::simulation::model::ModelKeyError),
}

#[implements("FR-920-AC-15")]
fn digital_members_vector<T>(
    scope: Option<&document::ModelKeyScope<'_>>,
    count: usize,
) -> Result<Vec<T>, DigitalProductMembersError> {
    match scope {
        Some(scope) => {
            scope
                .work(count.saturating_add(1))
                .map_err(DigitalProductMembersError::Admission)?;
            scope
                .vector(count)
                .map_err(DigitalProductMembersError::Admission)
        }
        None => Ok(Vec::with_capacity(count)),
    }
}

#[implements("FR-920-AC-15")]
fn digital_members_array<const N: usize>(
    scope: Option<&document::ModelKeyScope<'_>>,
    members: [Value; N],
) -> Result<Value, DigitalProductMembersError> {
    let mut result = digital_members_vector(scope, N)?;
    result.extend(members);
    Ok(Value::Array(result))
}

#[implements("FR-920-AC-15")]
fn digital_members_text(
    scope: Option<&document::ModelKeyScope<'_>>,
    text: &str,
) -> Result<Value, DigitalProductMembersError> {
    if let Some(scope) = scope {
        scope
            .work(text.len().saturating_add(1))
            .map_err(DigitalProductMembersError::Admission)?;
        scope
            .reserve(text.len())
            .map_err(DigitalProductMembersError::Admission)?;
    }
    let mut owned = String::new();
    owned.try_reserve_exact(text.len()).map_err(|_| {
        DigitalProductMembersError::Admission(fsl_eval::simulation::model::ModelKeyError::Encoding(
            fsl_foundation::diagnostic::EncodingRefusal::Allocation {
                requested: text.len(),
            },
        ))
    })?;
    owned.push_str(text);
    Ok(Value::String(owned))
}

#[implements("FR-920-AC-15")]
fn digital_members_count(
    scope: Option<&document::ModelKeyScope<'_>>,
    count: u64,
) -> Result<Value, DigitalProductMembersError> {
    if let Some(scope) = scope {
        scope
            .work(20)
            .map_err(DigitalProductMembersError::Admission)?;
    }
    // A u64 decimal fits in twenty stack bytes; only its admitted final text
    // is retained in the legacy member tree.
    let mut digits = [0_u8; 20];
    let mut at = digits.len();
    let mut rest = count;
    loop {
        at -= 1;
        digits[at] = b'0' + (rest % 10) as u8;
        rest /= 10;
        if rest == 0 {
            break;
        }
    }
    let text = std::str::from_utf8(&digits[at..]).map_err(|_| {
        DigitalProductMembersError::Shape(ExactProbabilityGraphError::InvalidDigitalKey)
    })?;
    digital_members_text(scope, text)
}

/// The checker's reader of a digital ProductKey, an extension of the base
/// [`DigitalProductKeyInput`] members.
pub trait DigitalProductKeyRead: Sized {
    /// The members of a digital ProductKey that
    /// [`digital_probability_product_key`] writes back to exactly `key`'s
    /// bytes; `None` for any other key, a region key or one carrying
    /// another key inside its model member included (FR-920).
    fn read(key: &ProbabilityProductKey) -> Option<Self>;
}

impl DigitalProductKeyRead for DigitalProductKeyInput {
    #[implements("FR-196-AC-6", "FR-920-AC-13")]
    fn read(key: &ProbabilityProductKey) -> Option<Self> {
        let root: Value = serde_json::from_slice(key.as_bytes()).ok()?;
        let input = digital_product_key_members(&root);
        filament_canonical::drop_value(root);
        let input = input?;
        let encoded = digital_probability_product_key(input.clone()).ok()?;
        (encoded == *key).then_some(input)
    }
}

fn digital_product_key_members(root: &Value) -> Option<DigitalProductKeyInput> {
    let [tag, binding, instance, activation, model, monitor, accumulator, pending] =
        root.as_array()?.as_slice()
    else {
        return None;
    };
    if tag.as_str()? != "filament.probability-product-key/v1"
        || !instance.is_null()
        || !activation.is_null()
    {
        return None;
    }
    let [model_tag, state] = model.as_array()?.as_slice() else {
        return None;
    };
    if model_tag.as_str()? != "filament.simulation.state-key/v1" {
        return None;
    }
    let [digital, discrete, unit, scale, clocks, claim_clock, tail] = state.as_array()?.as_slice()
    else {
        return None;
    };
    if digital.as_str()? != "digital" {
        return None;
    }
    let number = |value: &Value| value.as_str()?.parse::<u64>().ok();
    let clocks = clocks
        .as_array()?
        .iter()
        .map(|clock| {
            let [identity, value, cap] = clock.as_array()?.as_slice() else {
                return None;
            };
            Some(DigitalClockKey {
                identity: identity.clone(),
                value: number(value)?,
                cap: number(cap)?,
            })
        })
        .collect::<Option<Vec<_>>>()?;
    let (mut deadline, mut elapsed, mut window) = (None, None, None);
    if !claim_clock.is_null() {
        let [kind, bound, value] = claim_clock.as_array()?.as_slice() else {
            return None;
        };
        let bound = number(bound)?;
        match kind.as_str()? {
            "deadline" => {
                deadline = Some(DigitalDeadlineKey {
                    limit: bound,
                    elapsed: number(value)?,
                });
            }
            "elapsed" if value.is_null() => elapsed = Some((bound, None)),
            "elapsed" => elapsed = Some((bound, Some(number(value)?))),
            "window" => window = Some((bound, number(value)?)),
            _ => return None,
        }
    }
    let tail = match tail.as_str()? {
        "running" => DigitalTail::Running,
        "idle-ready" => DigitalTail::IdleReady,
        "idle-delayed" => DigitalTail::IdleDelayed,
        "idle-entry" => DigitalTail::IdleEntry,
        _ => return None,
    };
    let present = |value: &Value| (!value.is_null()).then(|| value.clone());
    Some(DigitalProductKeyInput {
        binding: present(binding),
        discrete: discrete.clone(),
        unit: unit.clone(),
        scale: number(scale)?,
        clocks,
        deadline,
        tail,
        monitor: present(monitor).map(MonitorMember::from),
        accumulator: present(accumulator),
        pending: present(pending),
        elapsed,
        window,
    })
}

fn canonical_json(value: &Value) -> Result<Vec<u8>, ExactProbabilityGraphError> {
    filament_canonical::to_vec(value, filament_canonical::Limits::new(u64::MAX))
        .map_err(|_| ExactProbabilityGraphError::ExpansionRefused)
}

/// The scheduler objective for an exact event or expected-reward certificate.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum ProbabilityObjective {
    /// The minimum over all enabled actions.
    Minimum,
    /// The maximum over all enabled actions.
    Maximum,
    /// A workload with exactly one enabled probability distribution.
    Workload,
    /// A workload that leaves the scheduler a choice (a unit delay against an
    /// idle delay, or a free delay, FR-204): the minimum over those choices
    /// only, for a `>=` bound.
    WorkloadMinimum,
    /// As [`Self::WorkloadMinimum`], the maximum, for a `<=` bound.
    WorkloadMaximum,
}

/// Evidence produced only by the independent exact certificate checker.
/// Its checked value cannot be constructed or changed by downstream callers.
#[derive(Debug, Eq, PartialEq)]
pub struct ExactProbabilityAcceptance {
    // Total admitted initial coverage. None retains the older single-root profiles;
    // a None value in this list is independently proved nonactivation.
    initial_values: Option<CheckedInitialValues>,
    value: Rational,
    side: ProbabilityBoundSide,
    certificate: ExactProbabilityCertificate,
    document: Option<Box<[u8]>>,
    // The FR-1042 side this acceptance certified; absent for an exact value.
    bound: Option<CheckedBound>,
    // The action the checker selected at each existential state of a bound
    // document, in key order; empty where no existential choice was checked.
    policy: Vec<(ProbabilityProductKey, crate::ProductAction)>,
}

#[derive(Debug, Eq, PartialEq)]
struct CheckedInitialValues {
    values: Vec<(u32, Option<Rational>)>,
    // The instance each entry of `values` was read for, in the same order.
    bindings: Vec<Option<ObjectReference>>,
    // The `on each` object beside an `over` binding, in the same order.
    // `None` for one entry per initial root of an unconditional claim, which
    // has no instance and states the claim's extremum; a conditional entry
    // states none.
    instances: Option<Vec<Option<ObjectReference>>>,
}

/// Pairing facts established by the checker, never by a settlement caller.
#[derive(Clone, Debug, Eq, PartialEq)]
struct CheckedBoundSettlement {
    role: CertificateRole,
    identity: ObligationIdentity,
    roots: Vec<ProbabilityProductKey>,
}

#[derive(Clone, Debug, Eq, PartialEq)]
struct CheckedBound {
    kind: SubsystemBoundKind,
    settlement: Option<CheckedBoundSettlement>,
}

impl From<SubsystemBoundKind> for CheckedBound {
    #[implements("FR-1042-AC-37")]
    fn from(kind: SubsystemBoundKind) -> Self {
        Self {
            kind,
            settlement: None,
        }
    }
}

impl ExactProbabilityAcceptance {
    /// Canonical document bytes when this token was produced by the document checker.
    pub fn document(&self) -> Option<&[u8]> {
        self.document.as_deref()
    }
    /// The FR-1042 side (`lower` or `upper`) this acceptance certified, absent
    /// for an exact value.
    #[implements("FR-1042-AC-37")]
    pub fn bound(&self) -> Option<SubsystemBoundKind> {
        self.bound.as_ref().map(|bound| bound.kind)
    }
    /// This bound was checked against the claim's inclusive threshold.
    #[implements("FR-1042-AC-16", "FR-1042-AC-37")]
    pub fn is_claim_bound(&self) -> bool {
        self.bound.is_some()
            && self
                .bound
                .as_ref()
                .and_then(|bound| bound.settlement.as_ref())
                .is_some_and(|checked| checked.role == CertificateRole::Claim)
    }

    /// This bound was checked as the counterpart of the same obligation and
    /// ordered initial states as `claim`.
    #[implements("FR-1042-AC-37")]
    pub fn is_counterpart_of(&self, claim: &Self) -> bool {
        let (Some(counterpart), Some(claim)) = (
            self.bound
                .as_ref()
                .and_then(|bound| bound.settlement.as_ref()),
            claim
                .bound
                .as_ref()
                .and_then(|bound| bound.settlement.as_ref()),
        ) else {
            return false;
        };
        counterpart.role == CertificateRole::Counterpart
            && claim.role == CertificateRole::Claim
            && counterpart.identity == claim.identity
            && counterpart.roots == claim.roots
    }
    /// FR-1042: the action the checker selected at each existential state of a
    /// bound document, hinted or the first satisfying one in canonical
    /// full-product-action order, in key order. Empty for a document that
    /// checks no existential choice.
    pub fn policy(&self) -> &[(ProbabilityProductKey, crate::ProductAction)] {
        &self.policy
    }
    /// The exact certificate this checker accepted, retained with its token.
    pub fn certificate(&self) -> &ExactProbabilityCertificate {
        &self.certificate
    }
    /// The independently checked initial value, or the least favourable
    /// activating initial value for a conditional measure certificate.
    pub fn value(&self) -> &Rational {
        &self.value
    }

    /// The authored bound side checked against that value.
    pub fn side(&self) -> ProbabilityBoundSide {
        self.side
    }
}

/// A proof with no numeric value, accepted by the independent checker: a
/// vacuous one, whose activation it proved unreachable, or an expected time it
/// proved infinite. Only the checker builds one.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct ProbabilityValueFreeAcceptance {
    document: Box<[u8]>,
    side: ProbabilityBoundSide,
}
impl ProbabilityValueFreeAcceptance {
    /// The accepted document's canonical bytes.
    pub fn document(&self) -> &[u8] {
        &self.document
    }
    /// The authored claim direction, without an invented conditional value.
    pub fn side(&self) -> ProbabilityBoundSide {
        self.side
    }
}

/// The result of checking an exact-value certificate against a graph.
#[derive(Debug, Eq, PartialEq)]
pub enum ExactProbabilityCertificateCheck {
    /// Every value matches the independently evaluated graph and the initial
    /// value satisfies the claim bound.
    Accepted(Box<ExactProbabilityAcceptance>),
    /// Activation is unreachable; this certified proof has no numeric value.
    AcceptedVacuous(ProbabilityValueFreeAcceptance),
    /// Every scheduler's expected time is infinite, as the checker rederives
    /// from its own graph; an `>=` bound holds with no finite value.
    AcceptedInfinite(ProbabilityValueFreeAcceptance),
    /// The certificate fails a checked condition.
    Rejected(ProbabilityCertificateRejection),
    /// The checked subject has an empty `initial` list (FR-201 "Instancing
    /// outcomes", FR-125). Neither an acceptance, a rejection nor a refusal.
    NoInitialState,
    /// The checked subject has an initial state and no admitted key for the
    /// claim's `over` parameter or `on each` activation type (FR-201
    /// "Instancing outcomes", FR-125).
    NoInstance,
}

/// Enumerate an unbound reachability graph from the checked model itself.
/// Product keys use the FR-196 v1 array with only the model component set;
/// monitor, accumulator, and pending controls are null in this bounded slice.
///
/// This adapter intentionally refuses draws with multiple post-states and
/// stops at explicit limits. It is a bounded exact-check foundation, not a
/// complete probabilistic product implementation.
#[allow(clippy::too_many_arguments)]
fn enumerate_model_graph<P: StatePredicate>(
    system: &ModelSystem<'_>,
    target: &P,
    binding: Option<&ObjectReference>,
    workload: Option<&Workload>,
    max_states: usize,
    max_edges: usize,
    cancel: &Cancel,
    meter: &ProbabilityCheck<'_>,
    stop_at_target: bool,
    visit: &mut impl FnMut(&ProbabilityProductKey, &ModelSimState),
    failure: &mut impl FnMut(crate::ExactProbBuildIssue),
) -> Result<CheckerGraph, ExactProbabilityGraphError> {
    let key_of = |state: &ModelSimState| {
        let (model_bytes, _) = system
            .state_key(
                state,
                filament_semantic_value::identity_limits::IdentityLimits::default(),
                &meter.ctx(),
            )
            .map_err(state_key_error)?;
        model_state_product_key(binding, &model_bytes)
    };
    enumerate_model_graph_with_keys(
        system,
        Some(target),
        binding,
        workload,
        max_states,
        max_edges,
        cancel,
        meter,
        stop_at_target,
        &key_of,
        &mut |key, state| {
            visit(key, state);
            Ok(())
        },
        failure,
    )
}

#[allow(clippy::too_many_arguments)]
fn enumerate_model_graph_with_keys<P: StatePredicate>(
    system: &ModelSystem<'_>,
    target: Option<&P>,
    binding: Option<&ObjectReference>,
    workload: Option<&Workload>,
    max_states: usize,
    max_edges: usize,
    cancel: &Cancel,
    meter: &ProbabilityCheck<'_>,
    stop_at_target: bool,
    key_of: &impl Fn(&ModelSimState) -> Result<ProbabilityProductKey, ExactProbabilityGraphError>,
    visit: &mut impl FnMut(
        &ProbabilityProductKey,
        &ModelSimState,
    ) -> Result<(), ExactProbabilityGraphError>,
    failure: &mut impl FnMut(crate::ExactProbBuildIssue),
) -> Result<CheckerGraph, ExactProbabilityGraphError> {
    enumerate_model_graph_with_keys_and_reservation(
        system,
        target,
        binding,
        workload,
        max_states,
        max_edges,
        cancel,
        meter,
        stop_at_target,
        key_of,
        &mut |_| Ok(()),
        #[cfg(feature = "test-support")]
        &mut |_| {},
        visit,
        failure,
    )
}

#[allow(clippy::too_many_arguments)]
fn enumerate_model_graph_with_keys_and_reservation<P: StatePredicate>(
    system: &ModelSystem<'_>,
    target: Option<&P>,
    binding: Option<&ObjectReference>,
    workload: Option<&Workload>,
    max_states: usize,
    max_edges: usize,
    cancel: &Cancel,
    meter: &ProbabilityCheck<'_>,
    stop_at_target: bool,
    key_of: &impl Fn(&ModelSimState) -> Result<ProbabilityProductKey, ExactProbabilityGraphError>,
    reserve: &mut impl FnMut(usize) -> Result<(), ExactProbabilityGraphError>,
    #[cfg(feature = "test-support")] observe: &mut dyn FnMut(ProbabilityWitnessSemanticPhase),
    visit: &mut impl FnMut(
        &ProbabilityProductKey,
        &ModelSimState,
    ) -> Result<(), ExactProbabilityGraphError>,
    failure: &mut impl FnMut(crate::ExactProbBuildIssue),
) -> Result<CheckerGraph, ExactProbabilityGraphError> {
    let mut distributions =
        |state: &ModelSimState, failure: &mut dyn FnMut(crate::ExactProbBuildIssue)| {
            model_distributions_observing(
                system,
                state,
                workload,
                cancel,
                meter,
                #[cfg(feature = "test-support")]
                observe,
                failure,
            )
        };
    enumerate_model_graph_with_distributions(
        system,
        target,
        binding,
        max_states,
        max_edges,
        cancel,
        meter,
        stop_at_target,
        key_of,
        reserve,
        &mut distributions,
        visit,
        failure,
    )
}

#[allow(clippy::too_many_arguments)]
fn enumerate_model_graph_with_distributions<P: StatePredicate>(
    system: &ModelSystem<'_>,
    target: Option<&P>,
    binding: Option<&ObjectReference>,
    max_states: usize,
    max_edges: usize,
    cancel: &Cancel,
    meter: &ProbabilityCheck<'_>,
    stop_at_target: bool,
    key_of: &impl Fn(&ModelSimState) -> Result<ProbabilityProductKey, ExactProbabilityGraphError>,
    reserve: &mut impl FnMut(usize) -> Result<(), ExactProbabilityGraphError>,
    distributions: &mut impl FnMut(
        &ModelSimState,
        &mut dyn FnMut(crate::ExactProbBuildIssue),
    ) -> Result<Vec<ModelDistribution>, ExactProbabilityGraphError>,
    visit: &mut impl FnMut(
        &ProbabilityProductKey,
        &ModelSimState,
    ) -> Result<(), ExactProbabilityGraphError>,
    failure: &mut impl FnMut(crate::ExactProbBuildIssue),
) -> Result<CheckerGraph, ExactProbabilityGraphError> {
    enumerate_model_graph_visiting(
        system,
        target,
        binding,
        max_states,
        max_edges,
        cancel,
        meter,
        stop_at_target,
        None,
        key_of,
        reserve,
        distributions,
        ModelVisitPhase::BeforeTarget,
        &mut |key, state, _| visit(key, state),
        &mut |_| {},
        failure,
    )
}

#[derive(Clone, Copy, Eq, PartialEq)]
enum ModelVisitPhase {
    BeforeTarget,
    AfterTarget,
}

/// Rebuild the model graph breadth-first from the one initial state.
///
/// With `expand`, only those keys are expanded (FSpec FR-411 "Evidence on a
/// partial product"): every other reached state has its target read and is kept
/// with no choices, and is never passed to `visit`. `max_states` then bounds
/// nothing here, since the caller bounds `expand` by it, and `max_edges` still
/// bounds the successors kept.
#[allow(clippy::too_many_arguments)]
#[implements("FR-201-AC-67")]
fn enumerate_model_graph_visiting<P: StatePredicate>(
    system: &ModelSystem<'_>,
    target: Option<&P>,
    binding: Option<&ObjectReference>,
    max_states: usize,
    max_edges: usize,
    cancel: &Cancel,
    meter: &ProbabilityCheck<'_>,
    stop_at_target: bool,
    expand: Option<&BTreeSet<ProbabilityProductKey>>,
    key_of: &impl Fn(&ModelSimState) -> Result<ProbabilityProductKey, ExactProbabilityGraphError>,
    reserve: &mut impl FnMut(usize) -> Result<(), ExactProbabilityGraphError>,
    distributions: &mut impl FnMut(
        &ModelSimState,
        &mut dyn FnMut(crate::ExactProbBuildIssue),
    ) -> Result<Vec<ModelDistribution>, ExactProbabilityGraphError>,
    visit_phase: ModelVisitPhase,
    visit: &mut impl FnMut(
        &ProbabilityProductKey,
        &ModelSimState,
        Option<bool>,
    ) -> Result<(), ExactProbabilityGraphError>,
    undefined: &mut impl FnMut(fsl_eval::temporal::UndefinedCause),
    failure: &mut impl FnMut(crate::ExactProbBuildIssue),
) -> Result<CheckerGraph, ExactProbabilityGraphError> {
    let bindings = [binding];
    enumerate_model_graph_visiting_bindings(
        system,
        target,
        &bindings,
        max_states,
        max_edges,
        cancel,
        meter,
        stop_at_target,
        expand,
        &|state, _| key_of(state),
        reserve,
        distributions,
        visit_phase,
        visit,
        undefined,
        failure,
    )
}

#[allow(clippy::too_many_arguments)]
#[implements("FR-203-AC-24")]
fn enumerate_model_graph_visiting_bindings<P: StatePredicate>(
    system: &ModelSystem<'_>,
    target: Option<&P>,
    bindings: &[Option<&ObjectReference>],
    max_states: usize,
    max_edges: usize,
    cancel: &Cancel,
    meter: &ProbabilityCheck<'_>,
    stop_at_target: bool,
    expand: Option<&BTreeSet<ProbabilityProductKey>>,
    key_of: &impl Fn(
        &ModelSimState,
        Option<&ObjectReference>,
    ) -> Result<ProbabilityProductKey, ExactProbabilityGraphError>,
    reserve: &mut impl FnMut(usize) -> Result<(), ExactProbabilityGraphError>,
    distributions: &mut impl FnMut(
        &ModelSimState,
        &mut dyn FnMut(crate::ExactProbBuildIssue),
    ) -> Result<Vec<ModelDistribution>, ExactProbabilityGraphError>,
    visit_phase: ModelVisitPhase,
    visit: &mut impl FnMut(
        &ProbabilityProductKey,
        &ModelSimState,
        Option<bool>,
    ) -> Result<(), ExactProbabilityGraphError>,
    undefined: &mut impl FnMut(fsl_eval::temporal::UndefinedCause),
    failure: &mut impl FnMut(crate::ExactProbBuildIssue),
) -> Result<CheckerGraph, ExactProbabilityGraphError> {
    poll_cancel(cancel)?;
    let initial = system
        .try_initial(&mut meter.ctx_mut())
        .map_err(ExactProbabilityGraphError::NativeConstruction)?;
    if initial.is_empty() {
        return Err(ExactProbabilityGraphError::NoInitialState);
    }
    if max_states == 0 {
        return Err(ExactProbabilityGraphError::LimitReached);
    }
    let mut roots = Vec::with_capacity(initial.len().saturating_mul(bindings.len()));
    let mut pending = VecDeque::new();
    let mut seen = BTreeSet::new();
    for binding in bindings {
        for first in &initial {
            let root = key_of(first, *binding)?;
            let bytes = root
                .as_bytes()
                .len()
                .checked_mul(2)
                .and_then(|bytes| {
                    bytes.checked_add(std::mem::size_of::<(ProbabilityProductKey, ModelSimState)>())
                })
                .and_then(|bytes| bytes.checked_add(std::mem::size_of::<ProbabilityProductKey>()))
                .ok_or(ExactProbabilityGraphError::TooManyEdges)?;
            reserve(bytes)?;
            if seen.insert(root.clone()) {
                roots.push(root.clone());
                pending.push_back((root, first.clone(), *binding));
            }
        }
    }
    let mut states = BTreeMap::new();
    let mut actions_by_state = BTreeMap::new();
    let mut edge_count = 0usize;
    while let Some((key, state, binding)) = pending.pop_front() {
        poll_cancel(cancel)?;
        let expanded = expand.is_none_or(|named| named.contains(&key));
        if expanded && visit_phase == ModelVisitPhase::BeforeTarget {
            visit(&key, &state, None)?;
        }
        let terminal = if let Some(target) = target {
            let reading = system
                .state_predicates(&state, &[(target, binding)], &mut meter.ctx_mut())
                .map_err(|stop| {
                    if let Err(error) = poll_cancel(cancel) {
                        return error;
                    }
                    failure(crate::ExactProbBuildIssue::Expansion(stop));
                    ExactProbabilityGraphError::ExpansionRefused
                })?
                .into_iter()
                .next()
                .ok_or(ExactProbabilityGraphError::ExpansionRefused)?;
            match reading {
                fsl_eval::simulation::model::PredicateReading::True => Some(true),
                fsl_eval::simulation::model::PredicateReading::False => None,
                fsl_eval::simulation::model::PredicateReading::Refused(outcome) => {
                    failure(crate::ExactProbBuildIssue::PredicateShared(outcome));
                    return Err(ExactProbabilityGraphError::ExpansionRefused);
                }
                fsl_eval::simulation::model::PredicateReading::Undefined { cause, .. } => {
                    undefined(cause);
                    return Err(ExactProbabilityGraphError::ExpansionRefused);
                }
            }
        } else {
            None
        };
        if expanded && visit_phase == ModelVisitPhase::AfterTarget {
            visit(&key, &state, terminal)?;
        }
        let (choices, action_hints) = if !expanded || (terminal.is_some() && stop_at_target) {
            (Vec::new(), Vec::new())
        } else {
            let distributions = distributions(&state, failure)?;
            if distributions.is_empty() {
                reserve(std::mem::size_of::<(ProbabilityProductKey, CheckerState)>())?;
                states.insert(
                    key,
                    CheckerState {
                        terminal: terminal.or(Some(false)),
                        choices: Vec::new(),
                    },
                );
                continue;
            }
            reserve(
                distributions
                    .len()
                    .checked_mul(std::mem::size_of::<Vec<ProbabilityEdge>>())
                    .ok_or(ExactProbabilityGraphError::TooManyEdges)?,
            )?;
            let mut choices = Vec::with_capacity(distributions.len());
            let mut action_hints = Vec::with_capacity(distributions.len());
            for (action_hint, distribution) in distributions {
                poll_cancel(cancel)?;
                let mut choice = Vec::new();
                for (probability, successor) in distribution {
                    poll_cancel(cancel)?;
                    if probability.is_zero() {
                        continue;
                    }
                    let target_key = key_of(&successor, binding)?;
                    edge_count = edge_count
                        .checked_add(1)
                        .ok_or(ExactProbabilityGraphError::TooManyEdges)?;
                    if edge_count > max_edges {
                        return Err(ExactProbabilityGraphError::EdgeLimitReached);
                    }
                    reserve(
                        target_key
                            .as_bytes()
                            .len()
                            .checked_add(std::mem::size_of::<ProbabilityEdge>())
                            .ok_or(ExactProbabilityGraphError::TooManyEdges)?,
                    )?;
                    choice.push(ProbabilityEdge {
                        target: target_key.clone(),
                        probability,
                    });
                    if !seen.contains(&target_key) {
                        if expand.is_none() && seen.len() >= max_states {
                            return Err(ExactProbabilityGraphError::LimitReached);
                        }
                        reserve(
                            target_key
                                .as_bytes()
                                .len()
                                .checked_add(std::mem::size_of::<ProbabilityProductKey>())
                                .and_then(|bytes| {
                                    bytes.checked_add(std::mem::size_of::<(
                                        ProbabilityProductKey,
                                        ModelSimState,
                                    )>())
                                })
                                .ok_or(ExactProbabilityGraphError::TooManyEdges)?,
                        )?;
                        seen.insert(target_key.clone());
                        pending.push_back((target_key, successor, binding));
                    }
                }
                choices.push(choice);
                action_hints.push(action_hint);
            }
            (choices, action_hints)
        };
        reserve(std::mem::size_of::<(ProbabilityProductKey, CheckerState)>())?;
        states.insert(key.clone(), CheckerState { terminal, choices });
        if !action_hints.is_empty() {
            let action_bytes = action_hints.iter().fold(0usize, |total, action| {
                total
                    .saturating_add(std::mem::size_of::<Option<crate::Schedule>>())
                    .saturating_add(action.as_ref().map_or(0, |action| action.as_bytes().len()))
            });
            let action_bytes = action_bytes
                .saturating_add(std::mem::size_of::<(
                    ProbabilityProductKey,
                    Vec<Option<crate::Schedule>>,
                )>())
                .saturating_add(key.as_bytes().len());
            reserve(action_bytes)?;
            actions_by_state.insert(key, action_hints);
        }
    }
    let root = roots
        .first()
        .cloned()
        .ok_or(ExactProbabilityGraphError::NoInitialState)?;
    Ok(CheckerGraph {
        initial: root,
        initial_states: roots,
        states,
        scheduler_actions: Default::default(),
        actions_by_state: Some(actions_by_state),
    })
}

/// The key of an untimed model state whose claim control is absent: an
/// unbounded reachability form, which has no monitor, accumulator or
/// pending draw (FR-196). `binding` is the claim's bound `over` reference,
/// encoded as FR-181's reference triple, and
/// `model_bytes` the bare canonical FR-181 form returned by
/// `ModelSystem::state_key`. The parsed form is wrapped once with the
/// `filament.simulation.state-key/v1` domain. Construction uses finite
/// 1 GiB input/output and cumulative working-storage defaults. This is
/// the key the checker enumerates for the same state,
/// so a certificate built with it names the checker's states.
///
/// # Errors
///
/// [`ExactProbabilityGraphError::ExpansionRefused`] if the key cannot be
/// encoded.
pub fn model_state_product_key(
    binding: Option<&ObjectReference>,
    model_bytes: &[u8],
) -> Result<ProbabilityProductKey, ExactProbabilityGraphError> {
    document::model_product_key(
        binding,
        model_bytes,
        None,
        ProbabilityDocumentIoLimits::default(),
        &Cancel::new(),
    )
    .map_err(|_| ExactProbabilityGraphError::ExpansionRefused)
}

fn model_distributions(
    system: &ModelSystem<'_>,
    state: &ModelSimState,
    workload: Option<&Workload>,
    cancel: &Cancel,
    meter: &ProbabilityCheck<'_>,
    failure: &mut impl FnMut(crate::ExactProbBuildIssue),
) -> Result<Vec<ModelDistribution>, ExactProbabilityGraphError> {
    model_distributions_observing(
        system,
        state,
        workload,
        cancel,
        meter,
        #[cfg(feature = "test-support")]
        &mut |_| {},
        failure,
    )
}

fn model_distributions_observing(
    system: &ModelSystem<'_>,
    state: &ModelSimState,
    workload: Option<&Workload>,
    cancel: &Cancel,
    meter: &ProbabilityCheck<'_>,
    #[cfg(feature = "test-support")] observe: &mut dyn FnMut(ProbabilityWitnessSemanticPhase),
    failure: &mut dyn FnMut(crate::ExactProbBuildIssue),
) -> Result<Vec<ModelDistribution>, ExactProbabilityGraphError> {
    let mut expansion = |stop| {
        if let Err(error) = poll_cancel(cancel) {
            return error;
        }
        failure(crate::ExactProbBuildIssue::Expansion(stop));
        ExactProbabilityGraphError::ExpansionRefused
    };
    if let Some(workload) = workload {
        #[cfg(feature = "test-support")]
        observe(ProbabilityWitnessSemanticPhase::ExpansionEntered);
        let result = system.weighted_steps(state, workload, &mut meter.ctx_mut());
        #[cfg(feature = "test-support")]
        if cancel.tripped().is_none() {
            observe(ProbabilityWitnessSemanticPhase::ExpansionReturned);
        }
        let steps = result.map_err(&mut expansion)?.map_err(|stop| {
            failure(match stop {
                fsl_eval::simulation::model::Unsteppable::NotMarkov(cause) => {
                    crate::ExactProbBuildIssue::NotMarkov(cause)
                }
                fsl_eval::simulation::model::Unsteppable::UndecidedSuccessor(_) => {
                    crate::ExactProbBuildIssue::UndecidedSuccessor
                }
            });
            ExactProbabilityGraphError::ExpansionRefused
        })?;
        return workload_distribution(steps);
    }
    #[cfg(feature = "test-support")]
    observe(ProbabilityWitnessSemanticPhase::ExpansionEntered);
    let result = system.actions(state, &mut meter.ctx_mut());
    #[cfg(feature = "test-support")]
    if cancel.tripped().is_none() {
        observe(ProbabilityWitnessSemanticPhase::ExpansionReturned);
    }
    let actions = result.map_err(&mut expansion)?.map_err(|_| {
        failure(crate::ExactProbBuildIssue::UndecidedSuccessor);
        ExactProbabilityGraphError::ExpansionRefused
    })?;
    action_distributions(system, actions, cancel)
}

fn model_distributions_with_budget(
    system: &ModelSystem<'_>,
    state: &ModelSimState,
    workload: Option<&Workload>,
    identity: filament_semantic_value::identity_limits::IdentityLimits,
    admission: &mut ProbabilityKeyAdmission<'_, '_>,
    cancel: &Cancel,
) -> Result<Vec<ModelDistribution>, ProbabilityDocumentError> {
    if let Some(workload) = workload {
        let steps = system
            .weighted_steps_with_budget(state, workload, identity, &mut admission.meter().ctx_mut())
            .map_err(|error| admission.expansion_refusal(error))?
            .map_err(|stop| {
                ProbabilityDocumentError::Build(Box::new(match stop {
                    fsl_eval::simulation::model::Unsteppable::NotMarkov(cause) => {
                        crate::ExactProbBuildIssue::NotMarkov(cause)
                    }
                    fsl_eval::simulation::model::Unsteppable::UndecidedSuccessor(_) => {
                        crate::ExactProbBuildIssue::UndecidedSuccessor
                    }
                }))
            })?;
        return workload_distribution(steps).map_err(Into::into);
    }
    let actions = system
        .actions_with_budget(state, identity, &mut admission.meter().ctx_mut())
        .map_err(|error| admission.expansion_refusal(error))?
        .map_err(|_| {
            ProbabilityDocumentError::Build(Box::new(
                crate::ExactProbBuildIssue::UndecidedSuccessor,
            ))
        })?;
    action_distributions(system, actions, cancel).map_err(Into::into)
}

fn workload_distribution(
    steps: Vec<fsl_eval::simulation::model::WeightedStep>,
) -> Result<Vec<ModelDistribution>, ExactProbabilityGraphError> {
    if steps.iter().any(|step| {
        matches!(
            step.transition,
            fsl_eval::simulation::model::TransitionId::Stutter
        )
    }) {
        return if steps.len() == 1 {
            Ok(Vec::new())
        } else {
            Err(ExactProbabilityGraphError::UnsupportedDraw)
        };
    }
    Ok(vec![(
        None,
        steps
            .into_iter()
            .map(|step| (step.probability, step.post))
            .collect(),
    )])
}

fn action_distributions(
    system: &ModelSystem<'_>,
    actions: Vec<fsl_eval::simulation::model::Action>,
    cancel: &Cancel,
) -> Result<Vec<ModelDistribution>, ExactProbabilityGraphError> {
    let mut distributions = Vec::with_capacity(actions.len());
    for action in actions {
        poll_cancel(cancel)?;
        let mut distribution = Vec::with_capacity(action.draws.len());
        for draw in action.draws {
            poll_cancel(cancel)?;
            if draw.probability.is_zero() {
                continue;
            }
            if draw.successors.len() != 1 {
                return Err(ExactProbabilityGraphError::UnsupportedDraw);
            }
            let (_, successor) = draw
                .successors
                .into_iter()
                .next()
                .ok_or(ExactProbabilityGraphError::UnsupportedDraw)?;
            distribution.push((draw.probability, successor));
        }
        let schedule = crate::Schedule::of(system, &action.identity)
            .map_err(|_| ExactProbabilityGraphError::ExpansionRefused)?;
        distributions.push((Some(schedule), distribution));
    }
    Ok(distributions)
}

/// Whether `value` is above zero: a sign test, no arithmetic.
pub(crate) fn positive(value: &Rational) -> bool {
    !value.is_zero() && !value.numerator().is_negative()
}

/// Whether `value` is below zero: a sign test, no arithmetic.
pub(crate) fn negative(value: &Rational) -> bool {
    value.numerator().is_negative()
}

/// A bounded copy of a step's reward values, under the check.
pub(crate) fn copy_rewards(
    rewards: &[(filament_exact::Identifier, filament_exact::Value)],
    meter: &ProbabilityCheck<'_>,
) -> Result<Vec<(filament_exact::Identifier, filament_exact::Value)>, ProbabilityDocumentError> {
    let mut copied = Vec::new();
    meter.kernel(crate::certificate::exact_ops::growth(
        &mut copied,
        rewards.len(),
        meter,
    ))?;
    for (name, value) in rewards {
        let value = meter.kernel(value.checked_copy(meter.bounds(), meter.storage()))?;
        copied.push((name.clone(), value));
    }
    Ok(copied)
}

/// A bounded copy of a claim bound.
pub(crate) fn copy_bound(
    bound: &Bound,
    meter: &ProbabilityCheck<'_>,
) -> Result<Bound, ProbabilityDocumentError> {
    Ok(match bound {
        Bound::AtLeast(value) => Bound::AtLeast(meter.copy(value)?),
        Bound::AtMost(value) => Bound::AtMost(meter.copy(value)?),
    })
}

/// Where a claim's subject is placed in time, read under the caller's check.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) enum SubjectClock {
    /// The subject has a timed model.
    Timed,
    /// The subject has no timed model.
    Untimed,
    /// The timed subject is refused for another cause.
    Refused,
}

/// Place `claim`'s subject in time. Placing it may stop; that stop is the
/// error, never an answer.
pub(crate) fn subject_clock(
    system: &ModelSystem<'_>,
    claim: &CheckedProbabilisticClaim,
    meter: &ProbabilityCheck<'_>,
) -> Result<SubjectClock, ProbabilityDocumentError> {
    Ok(match timed_subject(system, claim, meter)? {
        Ok(_) => SubjectClock::Timed,
        Err(clock) => clock,
    })
}

/// `claim`'s timed subject, built under the caller's check, or where the
/// subject is placed when it has none. A stop building it is the error.
#[implements("FR-281-AC-6")]
pub(crate) fn timed_subject<'s, 'a>(
    system: &'s ModelSystem<'a>,
    claim: &CheckedProbabilisticClaim,
    meter: &ProbabilityCheck<'_>,
) -> Result<
    Result<fsl_eval::simulation::model::TimedSystem<'s, 'a>, SubjectClock>,
    ProbabilityDocumentError,
> {
    use fsl_eval::simulation::model::{TimedSubjectRefusal, TimedSystem};
    use fsl_eval::simulation::NotSimulated;
    let built = TimedSystem::for_subject(system, claim.subject(), &meter.ctx());
    match built {
        Ok(timed) => Ok(Ok(timed)),
        Err(TimedSubjectRefusal::NoTimedModel { .. }) => Ok(Err(SubjectClock::Untimed)),
        Err(TimedSubjectRefusal::Construction(stop)) => match stop {
            fsl_eval::simulation::ExpansionFailure::Stopped(record) => {
                Err(ProbabilityDocumentError::Stopped(Box::new(record)))
            }
            fsl_eval::simulation::ExpansionFailure::Allocation { .. }
            | fsl_eval::simulation::ExpansionFailure::Fault(_) => Ok(Err(SubjectClock::Refused)),
        },
        Err(TimedSubjectRefusal::Cancelled(cause)) => {
            Err(ProbabilityDocumentError::Cancelled(cause))
        }
        Err(TimedSubjectRefusal::NotSimulated(NotSimulated::Stopped(record))) => {
            Err(meter.stop_record_error(record))
        }
        Err(_) => Ok(Err(SubjectClock::Refused)),
    }
}

fn claim_workload<'a>(
    system: &ModelSystem<'a>,
    claim: &CheckedProbabilisticClaim,
) -> Result<Option<&'a Workload>, ExactProbabilityGraphError> {
    match &claim.scheduler() {
        ProbScheduler::Every => Ok(None),
        ProbScheduler::Workload(name) => system
            .input()
            .probabilistic
            .workload(name)
            .filter(|workload| {
                let package = workload
                    .model_key()
                    .or_else(|| {
                        workload
                            .operations()
                            .first()
                            .map(|(operation, _)| operation.key())
                    })
                    .map(|key| key.package.as_str());
                package.is_some_and(|package| claim.subject().owns(workload.model(), package))
            })
            .map(Some)
            .ok_or(ExactProbabilityGraphError::UnsupportedClaimForm),
    }
}

/// Independently enumerate and check a bounded unbound exact reachability
/// certificate against the supplied checked model system.
///
/// The caller constructs `system` from replay/recompiled subject inputs and
/// supplies the checked claim predicate. The certificate cannot supply graph
/// states or transitions. This slice handles one initial state and exact
/// draws with one successor each; unsupported shapes return an error.
#[allow(clippy::too_many_arguments)]
pub(crate) fn check_model_exact_reachability<P: StatePredicate>(
    system: &ModelSystem<'_>,
    target: &P,
    binding: Option<&ObjectReference>,
    workload: Option<&Workload>,
    certificate: &ExactProbabilityCertificate,
    objective: ProbabilityObjective,
    bound: &Bound,
    (max_states, max_edges): (usize, usize),
    cancel: &Cancel,
    meter: &ProbabilityCheck<'_>,
) -> Result<ExactProbabilityCertificateCheck, ExactProbabilityGraphError> {
    let graph = enumerate_model_graph(
        system,
        target,
        binding,
        workload,
        max_states,
        max_edges,
        cancel,
        meter,
        true,
        &mut |_, _| {},
        &mut |_| {},
    )?;
    check_exact_reachability(
        &graph,
        certificate,
        objective,
        bound,
        GraphCycles::Reject,
        cancel,
        meter,
    )
}

/// The state and edge ceilings of one independent exact probability graph.
#[derive(Clone, Copy, Debug)]
pub struct ExactGraphLimits {
    /// The most product states the graph may hold.
    pub max_states: usize,
    /// The most edges the graph may hold.
    pub max_edges: usize,
}

/// Bind `item` to its checked claim by complete obligation identity, then check the
/// certificate over that claim's target predicate and bound (FR-498).
///
/// The claim is the one whose `occurrence().node()` equals the obligation's
/// node; name, span and source order never select it. A claim without a
/// package identity is never bound, and neither is a claim of a list other
/// than the one `system` was built from.
/// Cancellation is polled while binding, enumerating and validating the
/// certificate; a stop retains the caller's cause and yields no acceptance.
pub(crate) fn check_claim_exact_reachability(
    system: &ModelSystem<'_>,
    claims: &[CheckedProbabilisticClaim],
    item: &ObligationIdentity,
    certificate: &ExactProbabilityCertificate,
    limits: ExactGraphLimits,
    cancel: &Cancel,
    meter: &ProbabilityCheck<'_>,
) -> Result<ExactProbabilityCertificateCheck, ExactProbabilityGraphError> {
    if !claims_match_evaluator(system, claims) {
        return Err(ExactProbabilityGraphError::ClaimNotBound);
    }
    let claim = bind_claim(claims, item, cancel)?;
    // The instancing outcomes come before the claim form is admitted.
    if let Some(outcome) = instancing_outcome(system, claim, &mut meter.ctx_mut())? {
        return Ok(outcome);
    }
    let ProbForm::Reach {
        bound,
        target: ReachTarget::Eventually(predicate),
    } = &claim.form()
    else {
        return Err(ExactProbabilityGraphError::UnsupportedClaimForm);
    };
    let objective = claim_objective(claim.scheduler(), bound);
    let instance = claim_binding(system, claim, meter.bounds(), meter.storage())?;
    check_model_exact_reachability(
        system,
        predicate,
        instance.as_ref().map(|bound| &bound.reference),
        claim_workload(system, claim)?,
        certificate,
        objective,
        bound,
        (limits.max_states, limits.max_edges),
        cancel,
        meter,
    )
}

/// Derive the complete request-item identity from the checked claim's own
/// occurrence using the qualified planner's claim identity contract. The
/// subject carries the owning model; the actual occurrence ordinal is retained.
///
/// # Errors
///
/// Returns `ClaimNotBound` for an unassembled claim, or the typed identity
/// error when the occurrence ordinal cannot be represented.
#[implements("FR-201-AC-87")]
pub(crate) fn probabilistic_claim_identity(
    occurrence: Option<&filament_semantic_value::provenance::OccurrenceKey>,
) -> Result<ObligationIdentity, ExactProbabilityGraphError> {
    let occurrence = occurrence.ok_or(ExactProbabilityGraphError::ClaimNotBound)?;
    // The checker derives the identity with its own code (FR-282): the
    // claim's node and ordinal, no owning model, and a typed refusal for an
    // ordinal that does not fit.
    let ordinal = occurrence.origin().ordinal();
    let ordinal = u32::try_from(ordinal).map_err(|_| {
        ExactProbabilityGraphError::ClaimIdentity(
            fsl_package_base::ObligationIdentityError::ClaimOrdinalOutOfRange { ordinal },
        )
    })?;
    Ok(ObligationIdentity::new(
        occurrence.node().clone(),
        None,
        ordinal,
    ))
}

/// The occurrence of source claim `claim` of `system`.
pub(crate) fn claim_occurrence<'a>(
    system: &'a ModelSystem<'_>,
    claim: &CheckedProbabilisticClaim,
) -> Option<&'a filament_semantic_value::provenance::OccurrenceKey> {
    system
        .input()
        .source_probabilistic?
        .claims()
        .iter()
        .find(|candidate| std::ptr::eq(*candidate, claim))
        .and_then(CheckedProbabilisticClaim::occurrence)
}

/// Bind a source claim before admitting its model subject.
pub fn bind_claim<'a>(
    claims: &'a [CheckedProbabilisticClaim],
    item: &ObligationIdentity,
    cancel: &Cancel,
) -> Result<&'a CheckedProbabilisticClaim, ExactProbabilityGraphError> {
    poll_cancel(cancel)?;
    let mut bound_claim = None;
    for claim in claims {
        poll_cancel(cancel)?;
        if claim
            .occurrence()
            .is_some_and(|key| key.node() == item.node())
            && (&probabilistic_claim_identity(claim.occurrence())? != item
                || bound_claim.replace(claim).is_some())
        {
            return Err(ExactProbabilityGraphError::ClaimNotBound);
        }
    }
    bound_claim.ok_or(ExactProbabilityGraphError::ClaimNotBound)
}

/// The one `over` instance of a claim and the reference its predicates read.
#[derive(Clone, Debug)]
pub struct ClaimBinding {
    /// The instance in its population's universe.
    pub instance: ModelInstance,
    /// The object reference the instance binds the claim's parameter to.
    pub reference: ObjectReference,
}

/// The binding of `claim`'s `over` parameter in `system`: `None` for a claim
/// with no `over`, the one instance otherwise.
///
/// # Errors
///
/// [`ExactProbabilityGraphError::NoInitialState`] or
/// [`ExactProbabilityGraphError::NoInstance`] for the instancing outcomes;
/// [`ExactProbabilityGraphError::UnsupportedBinding`] when the parameter is
/// not an object reference or has several instances (this slice checks one);
/// [`ExactProbabilityGraphError::ConflictingIdentity`],
/// [`ExactProbabilityGraphError::RequiresBound`] and
/// [`ExactProbabilityGraphError::ExtentLimit`] when the universe is unbounded or
/// its classification reached its limit; [`ExactProbabilityGraphError::ExpansionRefused`]
/// when the subject cannot otherwise enumerate or reference them.
#[implements("FR-125-AC-9", "FR-203-AC-35")]
pub(crate) fn claim_binding(
    system: &ModelSystem<'_>,
    claim: &CheckedProbabilisticClaim,
    bounds: &filament_exact::Bounds,
    storage: &filament_exact::StorageBudget,
) -> Result<Option<ClaimBinding>, ExactProbabilityGraphError> {
    let mut bindings = claim_bindings(system, claim, bounds, storage)?;
    match bindings.len() {
        0 => Ok(None),
        1 => Ok(bindings.pop()),
        _ => Err(ExactProbabilityGraphError::UnsupportedBinding),
    }
}

/// Every admitted object instance for unconditional exact product documents.
/// Conditional quantile paths retain [`claim_binding`]'s singular contract.
#[implements("FR-196-AC-10", "FR-196-AC-15", "FR-203-AC-23", "FR-203-AC-27")]
pub(crate) fn claim_bindings(
    system: &ModelSystem<'_>,
    claim: &CheckedProbabilisticClaim,
    bounds: &filament_exact::Bounds,
    storage: &filament_exact::StorageBudget,
) -> Result<Vec<ClaimBinding>, ExactProbabilityGraphError> {
    let Some(over) = &claim.over() else {
        return Ok(Vec::new());
    };
    let filament_exact::ValueType::Reference(object) = over.1 else {
        return Err(ExactProbabilityGraphError::UnsupportedBinding);
    };
    let instances =
        system
            .claim_instances(over.1, bounds, storage)
            .map_err(|refusal| match refusal {
                fsl_eval::simulation::model::NoClaimInstances::NotSimulated(error) => {
                    instance_graph_error(error)
                }
                fsl_eval::simulation::model::NoClaimInstances::NoInitialState => {
                    ExactProbabilityGraphError::NoInitialState
                }
                fsl_eval::simulation::model::NoClaimInstances::NoInstance => {
                    ExactProbabilityGraphError::NoInstance
                }
            })?;
    let mut bindings = Vec::new();
    bindings
        .try_reserve_exact(instances.as_slice().len())
        .map_err(|_| ExactProbabilityGraphError::TooManyEdges)?;
    for instance in instances.as_slice() {
        let reference = system
            .written_reference(object.clone(), instance, bounds, storage)
            .map_err(|stop| ExactProbabilityGraphError::NativeConstruction(stop.into()))?
            .map_err(|_| ExactProbabilityGraphError::ExpansionRefused)?;
        bindings.push(ClaimBinding {
            instance: instance.clone(),
            reference,
        });
    }
    Ok(bindings)
}

/// The checker's refusal for an instance set the subject could not list.
pub(crate) fn instance_graph_error(
    error: fsl_eval::simulation::NotSimulated,
) -> ExactProbabilityGraphError {
    match error {
        fsl_eval::simulation::NotSimulated::RequiresBound(_) => {
            ExactProbabilityGraphError::RequiresBound
        }
        fsl_eval::simulation::NotSimulated::Extent(
            fsl_semantics::family::ClassifyFailure::Limit(_),
        ) => ExactProbabilityGraphError::ExtentLimit,
        fsl_eval::simulation::NotSimulated::ConflictingIdentity(_) => {
            ExactProbabilityGraphError::ConflictingIdentity
        }
        _ => ExactProbabilityGraphError::ExpansionRefused,
    }
}

/// FR-201 "Instancing outcomes": the zero-instance outcome of `claim` over
/// `system`, `NoInitialState` or `NoInstance`, from the one
/// [`ModelSystem::claim_instances`] every route shares, in FR-125's order
/// (a missing universe first, then no initial state, then no instance), or
/// `None` when the claim has instances to check.
///
/// # Errors
///
/// [`ExactProbabilityGraphError::RequiresBound`],
/// [`ExactProbabilityGraphError::ExtentLimit`] or
/// [`ExactProbabilityGraphError::ExpansionRefused`] when a claim's object
/// type has no listable instance set.
#[implements("FR-201-AC-85", "FR-201-AC-86", "FR-203-AC-35")]
pub(crate) fn instancing_outcome(
    system: &ModelSystem<'_>,
    claim: &CheckedProbabilisticClaim,
    ctx: &mut fsl_eval::context::EvalContext<'_>,
) -> Result<Option<ExactProbabilityCertificateCheck>, ExactProbabilityGraphError> {
    use fsl_eval::simulation::model::NoClaimInstances;
    let each = claim.activation().value_type();
    let mut no_initial = false;
    let mut no_instance = false;
    let mut typed = false;
    // A required bound of any of the claim's types precedes every other
    // outcome of any of them.
    for value_type in claim.over().iter().map(|over| over.1).chain(each) {
        if let filament_exact::ValueType::Reference(object) = value_type {
            system
                .check_parameter_bound(object, ctx.bounds(), ctx.builder())
                .map_err(instance_graph_error)?;
        }
    }
    for value_type in claim.over().iter().map(|over| over.1).chain(each) {
        typed = true;
        match system.claim_instances(value_type, ctx.bounds(), ctx.builder()) {
            Ok(_) => {}
            Err(NoClaimInstances::NotSimulated(error)) => return Err(instance_graph_error(error)),
            Err(NoClaimInstances::NoInitialState) => no_initial = true,
            Err(NoClaimInstances::NoInstance) => no_instance = true,
        }
    }
    // A claim over no object type has no instance to miss, only an initial state.
    if !typed {
        no_initial = system.initial_iter().next_with(ctx).is_none();
    }
    Ok(if no_initial {
        Some(ExactProbabilityCertificateCheck::NoInitialState)
    } else if no_instance {
        Some(ExactProbabilityCertificateCheck::NoInstance)
    } else {
        None
    })
}

/// The scheduler objective the claim itself fixes (FR-198): a claim `under
/// every scheduler` must hold at the worst scheduler, the minimum for a `>=`
/// bound and the maximum for a `<=` bound; a workload has one distribution.
fn claim_objective(scheduler: &ProbScheduler, bound: &Bound) -> ProbabilityObjective {
    match (scheduler, bound) {
        (ProbScheduler::Workload(_), _) => ProbabilityObjective::Workload,
        (ProbScheduler::Every, Bound::AtLeast(_)) => ProbabilityObjective::Minimum,
        (ProbScheduler::Every, Bound::AtMost(_)) => ProbabilityObjective::Maximum,
    }
}

/// One successor and its exact probability mass.
#[derive(Debug)]
struct ProbabilityEdge {
    target: ProbabilityProductKey,
    probability: Rational,
}

/// One action's probabilistic successors.
type ProbabilityChoice = Vec<ProbabilityEdge>;
type ModelDistribution = (Option<crate::Schedule>, Vec<(Rational, ModelSimState)>);

/// One checker-enumerated state. This type is private so an eventual replay
/// facade owns graph construction instead of trusting solver data.
#[derive(Debug)]
struct CheckerState {
    terminal: Option<bool>,
    choices: Vec<ProbabilityChoice>,
}

/// The graph produced by a checker-side enumerator.
#[derive(Debug)]
struct CheckerGraph {
    initial: ProbabilityProductKey,
    initial_states: Vec<ProbabilityProductKey>,
    states: BTreeMap<ProbabilityProductKey, CheckerState>,
    /// Canonical action aliases for choices at timed mixed given/free races.
    /// Other checker graphs leave this empty.
    scheduler_actions: BTreeMap<ProbabilityProductKey, Vec<Vec<crate::ProductAction>>>,
    actions_by_state: Option<BTreeMap<ProbabilityProductKey, Vec<Option<crate::Schedule>>>>,
}

/// The strongly connected components of a checker-built graph, by iterative
/// Kosaraju: each node's component, the components in assignment order, and
/// whether each is closed (a bottom component). Neither recursion depth nor a
/// producer's component labels enter. `tick` is charged once per stack step,
/// assigned node, predecessor edge and successor edge.
#[allow(clippy::type_complexity)]
#[implements("FR-921-AC-23")]
fn bottom_components(
    edges: &[Vec<usize>],
    reverse: &[Vec<usize>],
    tick: &mut impl FnMut(ComponentPass) -> Result<(), ProbabilityDocumentError>,
) -> Result<(Vec<usize>, Vec<Vec<usize>>, Vec<bool>), ProbabilityDocumentError> {
    let (component_of, components) =
        crate::certificate::scc::component_assignment(edges, reverse, None, tick, || {
            ProbabilityDocumentError::Malformed
        })?;
    let mut bottom = vec![true; components.len()];
    for (state, successors) in edges.iter().enumerate() {
        for &next in successors {
            tick(ComponentPass::Assign)?;
            if component_of[state] != component_of[next] {
                bottom[component_of[state]] = false;
            }
        }
    }
    Ok((component_of, components, bottom))
}

fn topological_order(
    graph: &CheckerGraph,
    cancel: &Cancel,
) -> Result<Vec<ProbabilityProductKey>, ExactProbabilityGraphError> {
    let mut indegree = BTreeMap::new();
    for key in graph.states.keys() {
        poll_cancel(cancel)?;
        indegree.insert(key.clone(), 0_usize);
    }
    for state in graph.states.values() {
        for edge in state.choices.iter().flatten() {
            poll_cancel(cancel)?;
            if edge.probability.is_zero() {
                continue;
            }
            let Some(count) = indegree.get_mut(&edge.target) else {
                return Err(ExactProbabilityGraphError::MissingSuccessor);
            };
            *count = count
                .checked_add(1)
                .ok_or(ExactProbabilityGraphError::TooManyEdges)?;
        }
    }
    let mut ready = BTreeSet::new();
    for (key, degree) in &indegree {
        poll_cancel(cancel)?;
        if *degree == 0 {
            ready.insert(key.clone());
        }
    }
    let mut order = Vec::with_capacity(graph.states.len());
    while let Some(key) = ready.pop_first() {
        poll_cancel(cancel)?;
        order.push(key.clone());
        let Some(state) = graph.states.get(&key) else {
            return Err(ExactProbabilityGraphError::MissingSuccessor);
        };
        for edge in state.choices.iter().flatten() {
            poll_cancel(cancel)?;
            if edge.probability.is_zero() {
                continue;
            }
            let Some(count) = indegree.get_mut(&edge.target) else {
                return Err(ExactProbabilityGraphError::MissingSuccessor);
            };
            let Some(remaining) = count.checked_sub(1) else {
                return Err(ExactProbabilityGraphError::MissingSuccessor);
            };
            *count = remaining;
            if *count == 0 {
                ready.insert(edge.target.clone());
            }
        }
    }
    if order.len() == graph.states.len() {
        Ok(order)
    } else {
        Err(ExactProbabilityGraphError::Cycle)
    }
}

/// How a checked graph's cycles are treated.
#[derive(Clone, Copy)]
enum GraphCycles {
    /// The graph must be acyclic; any cycle is an error.
    Reject,
    /// Timed deadline graphs: closed nonprogressive action components are
    /// collapsed to their best exit.
    CollapseNonprogressive,
}

/// Check exact reachability values on a checker-owned graph.
///
/// The graph representation and this evaluator are independent of
/// `fsl-engine-probabilistic` and `fsl-analyze`. Under [`GraphCycles::Reject`] a cyclic graph is an error.
/// Under [`GraphCycles::CollapseNonprogressive`] closed nonprogressive action
/// components are reconstructed here and checked against their best exit
/// values before ordinary Bellman equations are checked.
#[implements("FR-201-AC-1")]
fn check_exact_reachability(
    graph: &CheckerGraph,
    certificate: &ExactProbabilityCertificate,
    objective: ProbabilityObjective,
    bound: &Bound,
    cycles: GraphCycles,
    cancel: &Cancel,
    meter: &ProbabilityCheck<'_>,
) -> Result<ExactProbabilityCertificateCheck, ExactProbabilityGraphError> {
    check_reachability_values(
        graph,
        certificate,
        objective,
        bound,
        cycles,
        ValueRelation::Exact,
        cancel,
        &mut GraphWork::unmetered(meter),
    )
}

/// FR-1042: whether the caller checks a document as the one the claim rests
/// on or as the other end of a value-bounds interval.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum CertificateRole {
    /// The claim side: an exact document, a `lower` document of an `AtLeast`
    /// claim or an `upper` document of an `AtMost` claim. Its initial value
    /// must meet the claim's threshold; a bound document of the other kind is
    /// rejected `Malformed` at `kind`.
    Claim,
    /// The counterpart of a value-bounds proof: a bound document that meets
    /// its own conditions and no threshold. Any other document is rejected
    /// `Malformed` at `kind`.
    Counterpart,
}

/// How a certified value relates to the Bellman value the checker recomputes
/// (FR-1042): equal, at most (`lower`) or at least (`upper`), with the role
/// a bound document was offered in.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
enum ValueRelation {
    Exact,
    Lower(CertificateRole),
    Upper(CertificateRole),
}

impl ValueRelation {
    /// The relation a document of bound `side` (none for an exact document)
    /// states when checked in `role`.
    fn of(side: Option<SubsystemBoundKind>, role: CertificateRole) -> Self {
        match side {
            None => Self::Exact,
            Some(SubsystemBoundKind::Lower) => Self::Lower(role),
            Some(SubsystemBoundKind::Upper) => Self::Upper(role),
        }
    }

    /// Whether `certified` stands in this relation to the recomputed `actual`.
    fn holds(
        self,
        certified: &Rational,
        actual: &Rational,
        work: &GraphWork<'_, '_>,
    ) -> Result<bool, ExactProbabilityGraphError> {
        Ok(match self {
            Self::Exact => certified == actual,
            Self::Lower(_) => work.cmp(certified, actual)?.is_le(),
            Self::Upper(_) => work.cmp(certified, actual)?.is_ge(),
        })
    }

    /// Whether the claim bound is tested at the initial value: for an exact
    /// value and for a claim-side bound, never for a counterpart.
    fn tests_threshold(self) -> bool {
        matches!(
            self,
            Self::Exact | Self::Lower(CertificateRole::Claim) | Self::Upper(CertificateRole::Claim)
        )
    }

    /// Whether a claim-side bound document has the kind opposite to the
    /// claim's direction.
    fn misplaced(self, bound: &Bound) -> bool {
        matches!(
            (self, bound),
            (Self::Lower(CertificateRole::Claim), Bound::AtMost(_))
                | (Self::Upper(CertificateRole::Claim), Bound::AtLeast(_))
        )
    }
}

/// The rejection of a document offered in a role its kind cannot fill.
fn misplaced_kind() -> ExactProbabilityCertificateCheck {
    ExactProbabilityCertificateCheck::Rejected(ProbabilityCertificateRejection {
        rule: ProbabilityCertificateRule::Malformed,
        at: ProbabilityCertificateLocus::Member("kind"),
    })
}

/// The check a graph pass runs under: its exact arithmetic always, and its
/// visit count when `counted`. An uncounted pass is for a caller that holds
/// no count.
struct GraphWork<'a, 'c> {
    check: &'a ProbabilityCheck<'c>,
    counted: bool,
    /// The stop that ended a pass: the caller reports it in place of the
    /// pass's `LimitReached`.
    spent: Option<ProbabilityDocumentError>,
}

/// A kernel stop of a graph pass, kept as the stop of its native expansion.
fn graph_stop(stop: filament_exact::Stop) -> ExactProbabilityGraphError {
    ExactProbabilityGraphError::NativeConstruction(stop.into())
}

impl<'a, 'c> GraphWork<'a, 'c> {
    /// A pass that counts its visits on `check`.
    fn metered(check: &'a ProbabilityCheck<'c>) -> Self {
        Self {
            check,
            counted: true,
            spent: None,
        }
    }

    /// A pass that runs its arithmetic under `check` and counts no visits.
    fn unmetered(check: &'a ProbabilityCheck<'c>) -> Self {
        Self {
            check,
            counted: false,
            spent: None,
        }
    }

    /// Count the `edges` a pass reads, each checked before it is visited.
    fn charge(&mut self, cancel: &Cancel, edges: usize) -> Result<(), ExactProbabilityGraphError> {
        if !self.counted {
            return Ok(());
        }
        self.check
            .visit_edges(edges)
            .map_err(|stop| match cancel.tripped() {
                Some(cause) => ExactProbabilityGraphError::Cancelled(cause),
                None => {
                    self.spent = Some(stop);
                    ExactProbabilityGraphError::LimitReached
                }
            })
    }

    fn rational(
        &self,
        operation: filament_exact::RationalArithmetic<'_>,
    ) -> Result<Rational, ExactProbabilityGraphError> {
        crate::certificate::exact_ops::rational(operation, self.check).map_err(graph_stop)
    }

    fn add(&self, a: &Rational, b: &Rational) -> Result<Rational, ExactProbabilityGraphError> {
        self.rational(filament_exact::RationalArithmetic::Add(a, b))
    }

    fn sub(&self, a: &Rational, b: &Rational) -> Result<Rational, ExactProbabilityGraphError> {
        self.rational(filament_exact::RationalArithmetic::Subtract(a, b))
    }

    fn mul(&self, a: &Rational, b: &Rational) -> Result<Rational, ExactProbabilityGraphError> {
        self.rational(filament_exact::RationalArithmetic::Multiply(a, b))
    }

    fn div(&self, a: &Rational, b: &Rational) -> Result<Rational, ExactProbabilityGraphError> {
        self.rational(filament_exact::RationalArithmetic::Divide(a, b))
    }

    fn cmp(&self, a: &Rational, b: &Rational) -> Result<Ordering, ExactProbabilityGraphError> {
        crate::certificate::exact_ops::order(a, b, self.check).map_err(graph_stop)
    }

    fn copy(&self, value: &Rational) -> Result<Rational, ExactProbabilityGraphError> {
        crate::certificate::exact_ops::copy_rational(value, self.check).map_err(graph_stop)
    }

    fn whole(&self, value: u64) -> Result<Rational, ExactProbabilityGraphError> {
        crate::certificate::exact_ops::whole(&Integer::from(value), self.check).map_err(graph_stop)
    }

    /// Admit `extra` more entries of `values` before it grows.
    fn grow<T>(&self, values: &mut Vec<T>, extra: usize) -> Result<(), ExactProbabilityGraphError> {
        crate::certificate::exact_ops::growth(values, extra, self.check).map_err(graph_stop)
    }

    /// The least (`Minimum`) or greatest (`Maximum`) of `values`, the first
    /// such in order; `None` for no value.
    fn best<'v>(
        &self,
        values: impl IntoIterator<Item = &'v Rational>,
        greatest: bool,
    ) -> Result<Option<&'v Rational>, ExactProbabilityGraphError> {
        let mut best: Option<&'v Rational> = None;
        for value in values {
            let replaces = match best {
                None => true,
                Some(held) => {
                    let order = self.cmp(value, held)?;
                    if greatest {
                        order.is_gt()
                    } else {
                        order.is_lt()
                    }
                }
            };
            if replaces {
                best = Some(value);
            }
        }
        Ok(best)
    }

    /// The initial state whose certified value is least (`AtLeast`) or
    /// greatest (`AtMost`), the first such in initial order: the root a claim
    /// bound is tested at.
    fn bound_initial<'v>(
        &self,
        graph: &'v CheckerGraph,
        values: &'v BTreeMap<ProbabilityProductKey, Rational>,
        bound: &Bound,
    ) -> Result<Option<(&'v ProbabilityProductKey, &'v Rational)>, ExactProbabilityGraphError> {
        let greatest = matches!(bound, Bound::AtMost(_));
        let mut chosen: Option<(&'v ProbabilityProductKey, &'v Rational)> = None;
        for key in &graph.initial_states {
            let Some(value) = values.get(key) else {
                continue;
            };
            let replaces = match chosen {
                None => true,
                Some((_, held)) => {
                    let order = self.cmp(value, held)?;
                    if greatest {
                        order.is_gt()
                    } else {
                        order.is_lt()
                    }
                }
            };
            if replaces {
                chosen = Some((key, value));
            }
        }
        Ok(chosen)
    }

    /// A bounded copy of `certificate`.
    fn certificate(
        &self,
        certificate: &ExactProbabilityCertificate,
    ) -> Result<ExactProbabilityCertificate, ExactProbabilityGraphError> {
        copy_certificate(certificate, self.check).map_err(graph_stop)
    }
}

/// A bounded copy of `certificate`: each value copied under `route`, the
/// list reserved before it grows.
pub(crate) fn copy_certificate(
    certificate: &ExactProbabilityCertificate,
    route: &impl crate::certificate::exact_ops::Route,
) -> Result<ExactProbabilityCertificate, filament_exact::Stop> {
    let mut values = Vec::new();
    crate::certificate::exact_ops::growth(&mut values, certificate.values.len(), route)?;
    for entry in &certificate.values {
        values.push(
            fsl_replay_base::probability_certificate_data::ExactProbabilityValue {
                state: entry.state.clone(),
                value: crate::certificate::exact_ops::copy_rational(&entry.value, route)?,
            },
        );
    }
    Ok(ExactProbabilityCertificate { values })
}

/// FR-204 "Zero-delay cycles": the value of the end component `members`
/// with an exit, its best exit for `objective` over the certified `values`.
/// Each member choice leaving the component is one exit, valued
/// `outside / (1 - internal)`: the mass it puts on the component's states is
/// re-drawn until it leaves. A component with no exit values 0. `Err(key)` is
/// the member at which a choice is not a distribution over valued states, an
/// `InequalityFails` locus. This is the one checker function for the rule.
#[implements("FR-921-AC-10", "FR-921-AC-15", "FR-921-AC-23")]
fn component_exit_value(
    graph: &CheckerGraph,
    members: &[ProbabilityProductKey],
    values: &BTreeMap<ProbabilityProductKey, Rational>,
    objective: ProbabilityObjective,
    cancel: &Cancel,
    work: &mut GraphWork<'_, '_>,
) -> Result<Result<Rational, ProbabilityProductKey>, ExactProbabilityGraphError> {
    poll_cancel(cancel)?;
    let zero = work.whole(0)?;
    let one = work.whole(1)?;
    let member_set = members.iter().collect::<BTreeSet<_>>();
    let mut exit_values = Vec::new();
    for key in members {
        let Some(state) = graph.states.get(key) else {
            return Ok(Err(key.clone()));
        };
        for choice in &state.choices {
            poll_cancel(cancel)?;
            work.charge(cancel, choice.len())?;
            let mut mass = work.copy(&zero)?;
            let mut internal = work.copy(&zero)?;
            let mut outside = work.copy(&zero)?;
            for edge in choice {
                poll_cancel(cancel)?;
                if work.cmp(&edge.probability, &zero)?.is_lt() {
                    return Ok(Err(key.clone()));
                }
                if edge.probability.is_zero() {
                    continue;
                }
                let Some(successor) = values.get(&edge.target) else {
                    return Ok(Err(key.clone()));
                };
                mass = work.add(&mass, &edge.probability)?;
                if member_set.contains(&edge.target) {
                    internal = work.add(&internal, &edge.probability)?;
                } else {
                    outside = work.add(&outside, &work.mul(&edge.probability, successor)?)?;
                }
            }
            if mass != one {
                return Ok(Err(key.clone()));
            }
            let denominator = work.sub(&one, &internal)?;
            if !denominator.is_zero() {
                work.grow(&mut exit_values, 1)?;
                exit_values.push(work.div(&outside, &denominator)?);
            }
        }
    }
    let greatest = match objective {
        ProbabilityObjective::Minimum => false,
        ProbabilityObjective::Maximum => true,
        ProbabilityObjective::Workload
        | ProbabilityObjective::WorkloadMinimum
        | ProbabilityObjective::WorkloadMaximum => {
            return Err(ExactProbabilityGraphError::UnsupportedClaimForm);
        }
    };
    Ok(Ok(match work.best(&exit_values, greatest)? {
        Some(best) => work.copy(best)?,
        None => zero,
    }))
}

/// FR-921 item 5's stopping check: whether every scheduler reaches a
/// terminal state with probability 1 once each end component in
/// `components` is taken as one state whose choices are its members' exits.
/// It computes the least set `F` that holds every terminal state and every
/// state each of whose choices has an edge of positive probability into `F`,
/// with one counter per state and one flag per choice, and returns the first
/// state in key order outside `F`, or `None` when `F` is every state. With
/// `F` every state, from any state some path of at most one step per state
/// reaches a terminal state under any choices, so a terminal state is reached
/// almost surely and Bellman optimality has one fixed point. A member choice
/// whose positive edges all stay in its component is no exit and is dropped;
/// a component without an exit, and a non-terminal state without a choice,
/// stays outside `F`.
#[implements("FR-921-AC-14", "FR-921-AC-23")]
fn stops_for_every_scheduler(
    graph: &CheckerGraph,
    components: &[Vec<ProbabilityProductKey>],
    cancel: &Cancel,
    work: &mut GraphWork<'_, '_>,
) -> Result<Option<ProbabilityProductKey>, ExactProbabilityGraphError> {
    let zero = work.whole(0)?;
    let keys: Vec<&ProbabilityProductKey> = graph.states.keys().collect();
    let index: BTreeMap<&ProbabilityProductKey, usize> = keys
        .iter()
        .enumerate()
        .map(|(at, key)| (*key, at))
        .collect();
    // Each state's node: its component's, or its own.
    let mut node = (0..keys.len()).collect::<Vec<_>>();
    for members in components {
        let Some(first) = members.first().and_then(|key| index.get(key)) else {
            continue;
        };
        for key in members {
            let at = *index
                .get(key)
                .ok_or(ExactProbabilityGraphError::MissingSuccessor)?;
            node[at] = *first;
        }
    }
    let mut in_component = vec![false; keys.len()];
    for members in components {
        for key in members {
            if let Some(at) = index.get(key) {
                in_component[*at] = true;
            }
        }
    }
    // The quotient's choices: (node, the targets' nodes it reaches).
    let mut choice_node = Vec::new();
    let mut open = vec![0_usize; keys.len()];
    let mut entering: Vec<Vec<usize>> = vec![Vec::new(); keys.len()];
    let mut in_f = vec![false; keys.len()];
    let mut ready = Vec::new();
    for (at, key) in keys.iter().enumerate() {
        poll_cancel(cancel)?;
        let state = &graph.states[*key];
        work.charge(cancel, state.choices.iter().map(Vec::len).sum())?;
        let from = node[at];
        if state.terminal.is_some() {
            if !in_f[from] {
                in_f[from] = true;
                ready.push(from);
            }
            continue;
        }
        for choice in &state.choices {
            let mut targets = Vec::new();
            for edge in choice {
                poll_cancel(cancel)?;
                if work.cmp(&edge.probability, &zero)?.is_le() {
                    continue;
                }
                let target = node[*index
                    .get(&edge.target)
                    .ok_or(ExactProbabilityGraphError::MissingSuccessor)?];
                if !(in_component[at] && target == from) {
                    targets.push(target);
                }
            }
            if in_component[at] && targets.is_empty() {
                continue;
            }
            let id = choice_node.len();
            choice_node.push(from);
            open[from] += 1;
            for target in targets {
                entering[target].push(id);
            }
        }
    }
    let mut hit = vec![false; choice_node.len()];
    while let Some(reached) = ready.pop() {
        poll_cancel(cancel)?;
        work.charge(cancel, entering[reached].len())?;
        for &id in &entering[reached] {
            if hit[id] {
                continue;
            }
            hit[id] = true;
            let from = choice_node[id];
            open[from] -= 1;
            if open[from] == 0 && !in_f[from] {
                in_f[from] = true;
                ready.push(from);
            }
        }
    }
    Ok(keys
        .iter()
        .enumerate()
        .find(|(at, _)| !in_f[node[*at]])
        .map(|(_, key)| (*key).clone()))
}

#[allow(clippy::too_many_arguments)]
fn check_reachability_values(
    graph: &CheckerGraph,
    certificate: &ExactProbabilityCertificate,
    objective: ProbabilityObjective,
    bound: &Bound,
    cycles: GraphCycles,
    relation: ValueRelation,
    cancel: &Cancel,
    work: &mut GraphWork<'_, '_>,
) -> Result<ExactProbabilityCertificateCheck, ExactProbabilityGraphError> {
    poll_cancel(cancel)?;
    if relation.misplaced(bound) {
        return Ok(misplaced_kind());
    }
    let values = match certificate_values(graph, certificate, cancel, false, work.check)? {
        CertificateValues::Complete(values) => values,
        CertificateValues::Partial { .. } => {
            return Err(ExactProbabilityGraphError::ExpansionRefused)
        }
        CertificateValues::Rejected(rejection) => {
            return Ok(ExactProbabilityCertificateCheck::Rejected(rejection));
        }
    };
    let zero = work.whole(0)?;
    let one = work.whole(1)?;
    let components = match cycles {
        GraphCycles::Reject => {
            topological_order(graph, cancel)?;
            Vec::new()
        }
        GraphCycles::CollapseNonprogressive => {
            nonprogressive_end_components(graph, cancel, None, work)?
        }
    };
    let mut component_of = BTreeMap::new();
    for (component, members) in components.iter().enumerate() {
        for key in members {
            component_of.insert(key.clone(), component);
        }
    }
    for members in &components {
        let actual = match component_exit_value(graph, members, &values, objective, cancel, work)? {
            Ok(actual) => actual,
            Err(key) => {
                return Ok(rejected(ProbabilityCertificateRule::InequalityFails, key));
            }
        };
        for key in members {
            let holds = match values.get(key) {
                Some(certified) => relation.holds(certified, &actual, work)?,
                None => false,
            };
            if !holds {
                return Ok(rejected(
                    ProbabilityCertificateRule::InequalityFails,
                    key.clone(),
                ));
            }
        }
    }
    for (key, state) in &graph.states {
        poll_cancel(cancel)?;
        if component_of.contains_key(key) {
            continue;
        }
        let actual = if let Some(target) = state.terminal {
            if target {
                work.copy(&one)?
            } else {
                work.copy(&zero)?
            }
        } else {
            if state.choices.is_empty()
                || (objective == ProbabilityObjective::Workload && state.choices.len() != 1)
            {
                return Ok(rejected(
                    ProbabilityCertificateRule::InequalityFails,
                    key.clone(),
                ));
            }
            let mut choice_values = Vec::new();
            work.grow(&mut choice_values, state.choices.len())?;
            for choice in &state.choices {
                poll_cancel(cancel)?;
                let mut mass = work.copy(&zero)?;
                let mut value = None;
                for edge in choice {
                    poll_cancel(cancel)?;
                    if work.cmp(&edge.probability, &zero)?.is_lt() {
                        return Ok(rejected(
                            ProbabilityCertificateRule::InequalityFails,
                            key.clone(),
                        ));
                    }
                    if edge.probability.is_zero() {
                        continue;
                    }
                    let Some(successor) = values.get(&edge.target) else {
                        return Ok(rejected(
                            ProbabilityCertificateRule::InequalityFails,
                            key.clone(),
                        ));
                    };
                    mass = work.add(&mass, &edge.probability)?;
                    if !successor.is_zero() {
                        let term = work.mul(&edge.probability, successor)?;
                        value = Some(match value {
                            Some(value) => work.add(&value, &term)?,
                            None => term,
                        });
                    }
                }
                if mass != one {
                    return Ok(rejected(
                        ProbabilityCertificateRule::InequalityFails,
                        key.clone(),
                    ));
                }
                choice_values.push(match value {
                    Some(value) => value,
                    None => work.copy(&zero)?,
                });
            }
            let best = match objective {
                ProbabilityObjective::Minimum => work.best(&choice_values, false)?,
                ProbabilityObjective::Maximum => work.best(&choice_values, true)?,
                ProbabilityObjective::Workload
                | ProbabilityObjective::WorkloadMinimum
                | ProbabilityObjective::WorkloadMaximum => choice_values.first(),
            };
            match best {
                Some(best) => work.copy(best)?,
                None => work.copy(&zero)?,
            }
        };
        let Some(certified) = values.get(key) else {
            return Ok(rejected(ProbabilityCertificateRule::Malformed, key.clone()));
        };
        // A decided state keeps its boundary value under every relation.
        let state_relation = if state.terminal.is_some() {
            ValueRelation::Exact
        } else {
            relation
        };
        if !state_relation.holds(certified, &actual, work)? {
            return Ok(rejected(
                ProbabilityCertificateRule::InequalityFails,
                key.clone(),
            ));
        }
    }

    let (initial_key, initial) = work
        .bound_initial(graph, &values, bound)?
        .ok_or(ExactProbabilityGraphError::NoInitialState)?;
    let meets_bound = !relation.tests_threshold()
        || match bound {
            Bound::AtLeast(threshold) => work.cmp(initial, threshold)?.is_ge(),
            Bound::AtMost(threshold) => work.cmp(initial, threshold)?.is_le(),
        };
    if !meets_bound {
        return Ok(rejected(
            ProbabilityCertificateRule::ThresholdMissed,
            initial_key.clone(),
        ));
    }
    poll_cancel(cancel)?;
    Ok(ExactProbabilityCertificateCheck::Accepted(Box::new(
        ExactProbabilityAcceptance {
            initial_values: None,
            bound: None,
            policy: Vec::new(),
            document: None,
            value: work.copy(initial)?,
            certificate: work.certificate(certificate)?,
            side: match bound {
                Bound::AtLeast(_) => ProbabilityBoundSide::AtLeast,
                Bound::AtMost(_) => ProbabilityBoundSide::AtMost,
            },
        },
    )))
}

/// How the certificate's values relate to the terminal-reward equations.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
enum RewardValues {
    /// Every value equals the best choice's expectation (`exact`, `lower`).
    Exact,
    /// Every value is at least the best choice's expectation (`upper`), and
    /// the threshold is strict: FR-877's `max E[...] < 0`.
    StrictUpper,
}

/// How [`check_exact_terminal_rewards`] establishes that its equations have
/// one solution.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
enum TerminalOrder {
    /// The graph must be acyclic; a cycle is an error.
    Topological,
    /// The caller has established that every state reaches a terminal state
    /// with positive probability under every choice (an absorbing chain), so
    /// Bellman equality at every state pins the values on a cyclic graph too.
    Absorbing,
    /// FR-921 item 5, over the choices a scheduler has: every end component
    /// is valued at its best exit and every scheduler must then reach a
    /// terminal state ([`stops_for_every_scheduler`]). Each value that is not
    /// a terminal's stands in `ValueRelation` to the recomputed one (FSpec
    /// FR-412's `exact`, `lower` and `upper` kinds).
    Stopping(ValueRelation),
}

/// Check the values of an expected terminal reward on an acyclic
/// checker-owned graph: a terminal state's value is its reward (zero when it
/// has none), every other state's value is the best choice's expectation.
/// FR-877's quantile transform is such a reward. Under
/// [`RewardValues::StrictUpper`] an initial value of exactly the threshold
/// sends the checker through the tight actions from the initial state, and it
/// rejects `InequalityFails` at the first state of `activated` they reach.
#[allow(clippy::too_many_arguments)]
#[implements("FR-921-AC-11")]
fn check_exact_terminal_rewards(
    graph: &CheckerGraph,
    rewards: &BTreeMap<ProbabilityProductKey, Rational>,
    certificate: &ExactProbabilityCertificate,
    objective: ProbabilityObjective,
    bound: &Bound,
    reading: RewardValues,
    side: ProbabilityBoundSide,
    activated: &BTreeSet<ProbabilityProductKey>,
    order: TerminalOrder,
    cancel: &Cancel,
    work: &mut GraphWork<'_, '_>,
) -> Result<ExactProbabilityCertificateCheck, ExactProbabilityGraphError> {
    poll_cancel(cancel)?;
    let values = match certificate_values(graph, certificate, cancel, false, work.check)? {
        CertificateValues::Complete(values) => values,
        CertificateValues::Partial { .. } => {
            return Err(ExactProbabilityGraphError::ExpansionRefused)
        }
        CertificateValues::Rejected(rejection) => {
            return Ok(ExactProbabilityCertificateCheck::Rejected(rejection));
        }
    };
    let mut components = Vec::new();
    let relation = match order {
        TerminalOrder::Topological => {
            topological_order(graph, cancel)?;
            ValueRelation::Exact
        }
        TerminalOrder::Absorbing => ValueRelation::Exact,
        TerminalOrder::Stopping(relation) => {
            components = nonprogressive_end_components(graph, cancel, None, work)?;
            if stops_for_every_scheduler(graph, &components, cancel, work)?.is_some() {
                return Err(ExactProbabilityGraphError::UnsupportedClaimForm);
            }
            relation
        }
    };
    let mut collapsed = BTreeSet::new();
    for members in &components {
        let actual = match component_exit_value(graph, members, &values, objective, cancel, work)? {
            Ok(actual) => actual,
            Err(key) => {
                return Ok(rejected(ProbabilityCertificateRule::InequalityFails, key));
            }
        };
        for key in members {
            let holds = match values.get(key) {
                Some(certified) => relation.holds(certified, &actual, work)?,
                None => false,
            };
            if !holds {
                return Ok(rejected(
                    ProbabilityCertificateRule::InequalityFails,
                    key.clone(),
                ));
            }
            collapsed.insert(key);
        }
    }
    let zero = work.whole(0)?;
    let one = work.whole(1)?;
    for (key, state) in &graph.states {
        poll_cancel(cancel)?;
        if collapsed.contains(key) {
            continue;
        }
        let actual = if state.terminal.is_some() {
            work.copy(rewards.get(key).unwrap_or(&zero))?
        } else {
            let Some((best, _)) =
                choice_values(state, &values, objective, &zero, &one, cancel, work)?
            else {
                return Ok(rejected(
                    ProbabilityCertificateRule::InequalityFails,
                    key.clone(),
                ));
            };
            best
        };
        let certified = values.get(key);
        // A terminal keeps its reward under every relation.
        let relation = if state.terminal.is_some() {
            ValueRelation::Exact
        } else {
            relation
        };
        let sound = match (reading, certified) {
            (_, None) => false,
            (RewardValues::Exact, Some(value)) => relation.holds(value, &actual, work)?,
            (RewardValues::StrictUpper, Some(value)) => work.cmp(value, &actual)?.is_ge(),
        };
        if !sound {
            return Ok(rejected(
                ProbabilityCertificateRule::InequalityFails,
                key.clone(),
            ));
        }
    }
    let (initial_key, initial) = work
        .bound_initial(graph, &values, bound)?
        .ok_or(ExactProbabilityGraphError::NoInitialState)?;
    let initial_key = initial_key.clone();
    let meets_bound = match (bound, reading) {
        (Bound::AtLeast(threshold), RewardValues::Exact) => work.cmp(initial, threshold)?.is_ge(),
        (Bound::AtMost(threshold), RewardValues::Exact) => work.cmp(initial, threshold)?.is_le(),
        (Bound::AtMost(threshold), RewardValues::StrictUpper) => {
            work.cmp(initial, threshold)?.is_lt()
        }
        // An upper certificate cannot prove a lower bound.
        (Bound::AtLeast(_), RewardValues::StrictUpper) => {
            return Err(ExactProbabilityGraphError::UnsupportedClaimForm);
        }
    };
    let accepted = |value: &Rational, work: &GraphWork<'_, '_>| {
        Ok(ExactProbabilityCertificateCheck::Accepted(Box::new(
            ExactProbabilityAcceptance {
                initial_values: None,
                bound: None,
                policy: Vec::new(),
                document: None,
                value: work.copy(value)?,
                certificate: work.certificate(certificate)?,
                side,
            },
        )))
    };
    if meets_bound || !relation.tests_threshold() {
        return accepted(initial, work);
    }
    let at_threshold = matches!(bound, Bound::AtLeast(t) | Bound::AtMost(t) if t == initial);
    if reading != RewardValues::StrictUpper || !at_threshold {
        return Ok(rejected(
            ProbabilityCertificateRule::ThresholdMissed,
            initial_key,
        ));
    }
    // FR-201's tight actions: the actions that attain each state's value,
    // followed breadth-first from the initial state, each layer in canonical
    // order. Reaching an activated state rejects at the first one; reaching
    // none accepts, since no scheduler then meets equality while activating.
    let mut seen = graph
        .initial_states
        .iter()
        .cloned()
        .collect::<BTreeSet<_>>();
    let mut layer = seen.clone();
    while !layer.is_empty() {
        poll_cancel(cancel)?;
        if let Some(key) = layer.iter().find(|key| activated.contains(*key)) {
            return Ok(rejected(
                ProbabilityCertificateRule::InequalityFails,
                key.clone(),
            ));
        }
        let mut next = BTreeSet::new();
        for key in &layer {
            let Some(state) = graph.states.get(key) else {
                return Err(ExactProbabilityGraphError::MissingSuccessor);
            };
            let Some(own) = values.get(key) else {
                return Err(ExactProbabilityGraphError::MissingSuccessor);
            };
            let Some((_, each)) =
                choice_values(state, &values, objective, &zero, &one, cancel, work)?
            else {
                continue;
            };
            for (choice, value) in state.choices.iter().zip(each) {
                if &value != own {
                    continue;
                }
                for edge in choice {
                    if !edge.probability.is_zero() && seen.insert(edge.target.clone()) {
                        next.insert(edge.target.clone());
                    }
                }
            }
        }
        layer = next;
    }
    accepted(initial, work)
}

/// The expectation of each choice of a nonterminal state under `values` and
/// the best of them; `None` for a state with no choice or a choice whose
/// probabilities are negative or do not sum to one.
#[implements("FR-203-AC-32")]
fn choice_values(
    state: &CheckerState,
    values: &BTreeMap<ProbabilityProductKey, Rational>,
    objective: ProbabilityObjective,
    zero: &Rational,
    one: &Rational,
    cancel: &Cancel,
    work: &GraphWork<'_, '_>,
) -> Result<Option<(Rational, Vec<Rational>)>, ExactProbabilityGraphError> {
    if state.choices.is_empty() {
        return Ok(None);
    }
    let mut each = Vec::new();
    work.grow(&mut each, state.choices.len())?;
    for choice in &state.choices {
        poll_cancel(cancel)?;
        let mut mass = work.copy(zero)?;
        let mut value = None;
        for edge in choice {
            poll_cancel(cancel)?;
            if work.cmp(&edge.probability, zero)?.is_lt() {
                return Ok(None);
            }
            if edge.probability.is_zero() {
                continue;
            }
            let Some(successor) = values.get(&edge.target) else {
                return Ok(None);
            };
            mass = work.add(&mass, &edge.probability)?;
            if !successor.is_zero() {
                let term = work.mul(&edge.probability, successor)?;
                value = Some(match value {
                    Some(value) => work.add(&value, &term)?,
                    None => term,
                });
            }
        }
        if mass != *one {
            return Ok(None);
        }
        each.push(match value {
            Some(value) => value,
            None => work.copy(zero)?,
        });
    }
    let best = match objective {
        ProbabilityObjective::Minimum => work.best(&each, false)?,
        ProbabilityObjective::Maximum => work.best(&each, true)?,
        ProbabilityObjective::Workload if each.len() == 1 => each.first(),
        ProbabilityObjective::Workload => {
            return Err(ExactProbabilityGraphError::UnsupportedClaimForm);
        }
        ProbabilityObjective::WorkloadMinimum | ProbabilityObjective::WorkloadMaximum => {
            return Err(ExactProbabilityGraphError::UnsupportedClaimForm);
        }
    };
    match best {
        Some(best) => {
            let best = work.copy(best)?;
            Ok(Some((best, each)))
        }
        None => Ok(None),
    }
}

enum CertificateValues {
    Complete(BTreeMap<ProbabilityProductKey, Rational>),
    Partial {
        values: BTreeMap<ProbabilityProductKey, Rational>,
        named: BTreeSet<ProbabilityProductKey>,
    },
    Rejected(ProbabilityCertificateRejection),
}

#[implements("FR-1042-AC-18", "FR-1042-AC-36")]
fn certificate_values(
    graph: &CheckerGraph,
    certificate: &ExactProbabilityCertificate,
    cancel: &Cancel,
    allow_partial_lower: bool,
    route: &(impl crate::certificate::exact_ops::Route + ?Sized),
) -> Result<CertificateValues, ExactProbabilityGraphError> {
    let mut values = BTreeMap::new();
    let mut previous = None;
    for entry in &certificate.values {
        poll_cancel(cancel)?;
        if previous.as_ref().is_some_and(|key| key >= &entry.state) {
            return Ok(CertificateValues::Rejected(
                ProbabilityCertificateRejection {
                    rule: ProbabilityCertificateRule::Malformed,
                    at: ProbabilityCertificateLocus::Member("values"),
                },
            ));
        }
        previous = Some(entry.state.clone());
        let value = crate::certificate::exact_ops::copy_rational(&entry.value, route)
            .map_err(graph_stop)?;
        if values.insert(entry.state.clone(), value).is_some() {
            return Ok(CertificateValues::Rejected(
                ProbabilityCertificateRejection {
                    rule: ProbabilityCertificateRule::Malformed,
                    at: ProbabilityCertificateLocus::Member("values"),
                },
            ));
        }
        document::observe_product_key_membership_check();
        if !graph.states.contains_key(&entry.state) {
            return Ok(CertificateValues::Rejected(
                ProbabilityCertificateRejection {
                    rule: ProbabilityCertificateRule::Malformed,
                    at: ProbabilityCertificateLocus::Member("values"),
                },
            ));
        }
    }
    if values.len() != graph.states.len() && allow_partial_lower {
        let named = values.keys().cloned().collect::<BTreeSet<_>>();
        for key in graph.states.keys() {
            if !values.contains_key(key) {
                let zero = crate::certificate::exact_ops::whole(&Integer::from(0_u64), route)
                    .map_err(graph_stop)?;
                values.insert(key.clone(), zero);
            }
        }
        return Ok(CertificateValues::Partial { values, named });
    }
    if values.len() != graph.states.len() {
        poll_cancel(cancel)?;
        return Ok(CertificateValues::Rejected(
            ProbabilityCertificateRejection {
                rule: ProbabilityCertificateRule::Malformed,
                at: ProbabilityCertificateLocus::Member("values"),
            },
        ));
    }
    Ok(CertificateValues::Complete(values))
}

/// Which actions an end component may keep inside it.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
enum ComponentKind {
    /// Only actions that take no time (FR-924): the zero-time end components.
    ZeroTime,
    /// Any action: the maximal end components, which FR-924's Alur-Dill
    /// condition then sorts into progressive and not.
    Closed,
}

/// The end components of a checker graph that are checked as one state with
/// their exits (FR-924): the maximal zero-time end components, and every
/// maximal end component over all actions that is not progressive.
///
/// A zero-time component always lies inside one maximal end component, so a
/// zero-time component is dropped when a nonprogressive one holds it and kept
/// when the maximal one is progressive. Two components that overlap without
/// nesting are refused.
fn nonprogressive_end_components_by_kind(
    graph: &CheckerGraph,
    cancel: &Cancel,
    costs: Option<&BTreeMap<ProbabilityProductKey, Vec<Vec<Rational>>>>,
    work: &mut GraphWork<'_, '_>,
) -> Result<Vec<(ComponentKind, Vec<ProbabilityProductKey>)>, ExactProbabilityGraphError> {
    let zero = work.whole(0)?;
    let mut found: Vec<(ComponentKind, Vec<ProbabilityProductKey>)> = Vec::new();
    for members in end_components(graph, cancel, costs, ComponentKind::ZeroTime, work)? {
        found.push((ComponentKind::ZeroTime, members));
    }
    for members in end_components(graph, cancel, costs, ComponentKind::Closed, work)? {
        poll_cancel(cancel)?;
        let set = members.iter().collect::<BTreeSet<_>>();
        let index = members
            .iter()
            .enumerate()
            .map(|(index, key)| (key, index))
            .collect::<BTreeMap<_, _>>();
        let mut edges = Vec::new();
        for (from, key) in members.iter().enumerate() {
            let state = graph
                .states
                .get(key)
                .ok_or(ExactProbabilityGraphError::MissingSuccessor)?;
            for choice in &state.choices {
                let mut positive = Vec::new();
                work.grow(&mut positive, choice.len())?;
                for edge in choice {
                    if work.cmp(&edge.probability, &zero)?.is_gt() {
                        positive.push(edge);
                    }
                }
                if !positive.iter().all(|edge| set.contains(&edge.target)) {
                    continue;
                }
                for edge in positive {
                    if let Some(to) = index.get(&edge.target) {
                        work.grow(&mut edges, 1)?;
                        edges.push((from, *to));
                    }
                }
            }
        }
        let keys = members.iter().collect::<Vec<_>>();
        if !timed_axes::component_is_progressive(&keys, &edges) {
            found.push((ComponentKind::Closed, members));
        }
    }
    found.sort_by(|left, right| right.1.len().cmp(&left.1.len()).then(left.1.cmp(&right.1)));
    let mut kept: Vec<(ComponentKind, Vec<ProbabilityProductKey>)> = Vec::new();
    for (kind, members) in found {
        poll_cancel(cancel)?;
        let set = members.iter().collect::<BTreeSet<_>>();
        let mut nested = false;
        for (_, other) in &kept {
            let overlap = other.iter().filter(|key| set.contains(key)).count();
            if overlap == 0 {
                continue;
            }
            if overlap == members.len() {
                nested = true;
                break;
            }
            return Err(ExactProbabilityGraphError::UnsupportedClaimForm);
        }
        if !nested {
            kept.push((kind, members));
        }
    }
    kept.sort_by(|left, right| left.1.first().cmp(&right.1.first()));
    Ok(kept)
}

#[implements("FR-921-AC-23")]
fn nonprogressive_end_components(
    graph: &CheckerGraph,
    cancel: &Cancel,
    costs: Option<&BTreeMap<ProbabilityProductKey, Vec<Vec<Rational>>>>,
    work: &mut GraphWork<'_, '_>,
) -> Result<Vec<Vec<ProbabilityProductKey>>, ExactProbabilityGraphError> {
    Ok(
        nonprogressive_end_components_by_kind(graph, cancel, costs, work)?
            .into_iter()
            .map(|(_, members)| members)
            .collect(),
    )
}

/// Independently enumerate the maximal checker-side end components whose
/// action support is closed, restricted to the actions of `kind`.
fn end_components(
    graph: &CheckerGraph,
    cancel: &Cancel,
    costs: Option<&BTreeMap<ProbabilityProductKey, Vec<Vec<Rational>>>>,
    kind: ComponentKind,
    work: &mut GraphWork<'_, '_>,
) -> Result<Vec<Vec<ProbabilityProductKey>>, ExactProbabilityGraphError> {
    let keys = graph.states.keys().cloned().collect::<Vec<_>>();
    let indices = keys
        .iter()
        .enumerate()
        .map(|(index, key)| (key.clone(), index))
        .collect::<BTreeMap<_, _>>();
    let mut pending = vec![(0..keys.len()).collect::<BTreeSet<_>>()];
    let mut result: Vec<Vec<ProbabilityProductKey>> = Vec::new();
    let zero = work.whole(0)?;
    while let Some(mut candidate) = pending.pop() {
        loop {
            poll_cancel(cancel)?;
            let mut retained = BTreeSet::new();
            for state_index in &candidate {
                let Some(key) = keys.get(*state_index) else {
                    return Err(ExactProbabilityGraphError::MissingSuccessor);
                };
                let Some(state) = graph.states.get(key) else {
                    return Err(ExactProbabilityGraphError::MissingSuccessor);
                };
                work.charge(cancel, state.choices.iter().map(Vec::len).sum())?;
                let mut has_internal_action = false;
                for (choice_index, choice) in state.choices.iter().enumerate() {
                    let choice_costs = costs
                        .and_then(|costs| costs.get(key))
                        .and_then(|costs| costs.get(choice_index))
                        .map(Vec::as_slice);
                    if internal_nonprogressive_choice(
                        key,
                        choice,
                        choice_costs,
                        ComponentView {
                            candidate: &candidate,
                            indices: &indices,
                        },
                        &zero,
                        kind,
                        work,
                    )? {
                        has_internal_action = true;
                        break;
                    }
                }
                if has_internal_action {
                    retained.insert(*state_index);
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
        let mut adjacency = vec![Vec::new(); keys.len()];
        let mut reverse = vec![Vec::new(); keys.len()];
        for state_index in &candidate {
            let key = keys
                .get(*state_index)
                .ok_or(ExactProbabilityGraphError::MissingSuccessor)?;
            let state = graph
                .states
                .get(key)
                .ok_or(ExactProbabilityGraphError::MissingSuccessor)?;
            for (choice_index, choice) in state.choices.iter().enumerate() {
                let choice_costs = costs
                    .and_then(|costs| costs.get(key))
                    .and_then(|costs| costs.get(choice_index))
                    .map(Vec::as_slice);
                if !internal_nonprogressive_choice(
                    key,
                    choice,
                    choice_costs,
                    ComponentView {
                        candidate: &candidate,
                        indices: &indices,
                    },
                    &zero,
                    kind,
                    work,
                )? {
                    continue;
                }
                for edge in choice {
                    if !work.cmp(&edge.probability, &zero)?.is_gt() {
                        continue;
                    }
                    let target = *indices
                        .get(&edge.target)
                        .ok_or(ExactProbabilityGraphError::MissingSuccessor)?;
                    adjacency[*state_index].push(target);
                    reverse[target].push(*state_index);
                }
            }
        }
        let components = restricted_components(&candidate, &adjacency, &reverse, cancel)?;
        if components.len() == 1 && components[0] == candidate {
            result.push(candidate.iter().map(|index| keys[*index].clone()).collect());
        } else {
            pending.extend(components);
        }
    }
    result.sort_by(|left, right| left.first().cmp(&right.first()));
    Ok(result)
}

/// A candidate component and the graph indices of its states.
struct ComponentView<'a> {
    candidate: &'a BTreeSet<usize>,
    indices: &'a BTreeMap<ProbabilityProductKey, usize>,
}

fn internal_nonprogressive_choice(
    source: &ProbabilityProductKey,
    choice: &ProbabilityChoice,
    costs: Option<&[Rational]>,
    component: ComponentView<'_>,
    zero: &Rational,
    kind: ComponentKind,
    work: &GraphWork<'_, '_>,
) -> Result<bool, ExactProbabilityGraphError> {
    let ComponentView { candidate, indices } = component;
    let mut has_support = false;
    let clocks = timed_clock_count(source);
    let has_deadline = timed_has_deadline(source);
    let mut positive_cost = false;
    for (edge_index, edge) in choice.iter().enumerate() {
        if work.cmp(&edge.probability, zero)?.is_le() {
            continue;
        }
        has_support = true;
        let Some(target) = indices.get(&edge.target) else {
            return Err(ExactProbabilityGraphError::MissingSuccessor);
        };
        if !candidate.contains(target)
            || (kind == ComponentKind::ZeroTime
                && !timed_axes::edge_is_zero_time(source, &edge.target))
        {
            return Ok(false);
        }
        if costs
            .and_then(|costs| costs.get(edge_index))
            .is_some_and(|cost| !cost.is_zero())
        {
            positive_cost = true;
        }
    }
    Ok(has_support && !(!has_deadline && clocks == Some(0) && positive_cost))
}

fn timed_clock_count(key: &ProbabilityProductKey) -> Option<usize> {
    let root: Value = serde_json::from_slice(key.as_bytes()).ok()?;
    root.get(4)?.get(1)?.get(4)?.as_array().map(Vec::len)
}

fn timed_has_deadline(key: &ProbabilityProductKey) -> bool {
    let Some(root) = serde_json::from_slice::<Value>(key.as_bytes()).ok() else {
        return false;
    };
    root.get(4)
        .and_then(|model| model.get(1))
        .and_then(|timed| timed.get(5))
        .and_then(Value::as_array)
        .and_then(|deadline| deadline.first())
        .and_then(Value::as_str)
        == Some("deadline")
}

#[implements("FR-201-AC-63")]
fn restricted_components(
    allowed: &BTreeSet<usize>,
    adjacency: &[Vec<usize>],
    reverse: &[Vec<usize>],
    cancel: &Cancel,
) -> Result<Vec<BTreeSet<usize>>, ExactProbabilityGraphError> {
    let selected: Vec<_> = (0..adjacency.len())
        .map(|state| allowed.contains(&state))
        .collect();
    let mut account = |event| match event {
        ComponentVisit::OrderRoot
        | ComponentVisit::OrderStep
        | ComponentVisit::AssignmentRoot
        | ComponentVisit::AssignmentNode => poll_cancel(cancel),
        ComponentVisit::AssignmentEdge => Ok(()),
        ComponentVisit::OrderNode | ComponentVisit::TarjanStep => Ok(()),
    };
    let (_, components) = crate::certificate::scc::component_assignment_with_visits(
        adjacency,
        reverse,
        Some(&selected),
        &mut account,
        || ExactProbabilityGraphError::MissingSuccessor,
    )?;
    Ok(components
        .into_iter()
        .map(|component| component.into_iter().collect())
        .collect())
}

/// Retain the original cancellation cause during source admission.
pub fn poll_cancel(cancel: &Cancel) -> Result<(), ExactProbabilityGraphError> {
    if let Some(cause) = cancel.tripped() {
        return Err(ExactProbabilityGraphError::Cancelled(cause));
    }
    if cancel.poll() {
        if let Some(cause) = cancel.tripped() {
            return Err(ExactProbabilityGraphError::Cancelled(cause));
        }
    }
    Ok(())
}

fn rejected(
    rule: ProbabilityCertificateRule,
    state: ProbabilityProductKey,
) -> ExactProbabilityCertificateCheck {
    ExactProbabilityCertificateCheck::Rejected(ProbabilityCertificateRejection {
        rule,
        at: ProbabilityCertificateLocus::ProductState(state),
    })
}

/// A model state key refusal as a graph error: a kernel stop keeps its stop.
pub(crate) fn state_key_error(
    error: fsl_eval::simulation::StateKeyError,
) -> ExactProbabilityGraphError {
    match error {
        fsl_eval::simulation::StateKeyError::Stopped(stop) => {
            ExactProbabilityGraphError::NativeConstruction(stop.into())
        }
        fsl_eval::simulation::StateKeyError::Encoding(_) => {
            ExactProbabilityGraphError::ExpansionRefused
        }
        fsl_eval::simulation::StateKeyError::NotAStop(failure) => {
            ExactProbabilityGraphError::NativeConstruction(crate::state_key_failure(failure))
        }
    }
}

#[cfg(test)]
mod deep_monitor_tests;

#[cfg(test)]
include!("probability_certificate_tests.rs");

mod initial_coverage;
pub use initial_coverage::InitialCoverage;
