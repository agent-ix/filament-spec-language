// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-201 exact-value certificate types and the independent Bellman checker
//! core. The bounded graph adapter below enumerates a checker-owned model
//! graph through `fsl-eval::ModelSystem`; it does not consume analyzer output.

use filament_checked::model::task::Workload;
use filament_exact::{Cancel, CancelCause, Integer, Rational};
use fsl_semantics::check::Bound;
use std::collections::VecDeque;
use std::collections::{BTreeMap, BTreeSet};

use filament_exact::ObjectReference;
use fsl_eval::model_subject::ModelInstance;
use fsl_eval::simulation::model::{ModelSimState, ModelSystem};
use fsl_eval::simulation::TransitionSystem;
use fsl_semantics::check::{
    CheckedProbabilisticClaim, ProbForm, ProbScheduler, ReachTarget, StatePredicate,
};
use serde_json::{json, Value};

use fsl_package::ObligationIdentity;
use ix_trace_rs::implements;

/// Whether `claims` is the source claim list `system` was built from, and
/// names exactly the evaluator claims it admitted, compared through the
/// field-for-field projection used at checker assembly. An equal list checked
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
            .all(|(evaluator, source)| {
                *evaluator == fsl_semantics::evaluator::probabilistic_claim(source)
            })
}

mod bounded;
mod bounded_monitor;
mod key_admission;
pub use key_admission::ProbabilityKeyAdmission;
mod cyclic;
mod document;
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
pub(crate) use document::{clock_constraints, is_model_state_key};
pub use source::*;
#[cfg(feature = "test-support")]
pub use subject::PhaseProbe;
pub use subject::{ProbabilityCheckSubject, ProbabilitySubjectInput};
mod witness;
pub use witness::*;
mod monitor_member;
pub use monitor_member::MonitorMember;
mod region_key;
mod timed_axes;
pub use region_key::{ClaimClock, ClockPlace, Corner, RegionClock, RegionKey};
mod timed_chain;
pub use timed_chain::{
    ChainRefusal, ReproducedTimedChain, TimedChain, TimedChainBranch, TimedChainState,
};

/// A complete canonical product-state key, encoded by the checker.
#[derive(Clone, Debug, Eq, Ord, PartialEq, PartialOrd)]
pub struct ProbabilityProductKey(Vec<u8>);

impl ProbabilityProductKey {
    /// Construct a key from its canonical encoding.
    pub fn from_canonical_bytes(bytes: Vec<u8>) -> Self {
        Self(bytes)
    }

    /// The canonical product-state encoding.
    pub fn as_bytes(&self) -> &[u8] {
        &self.0
    }

    pub(crate) fn same_model_state_with_limits(
        &self,
        other: &Self,
        limits: ProbabilityDocumentIoLimits,
        cancel: &Cancel,
        storage: &mut u64,
    ) -> Result<bool, ProbabilityDocumentError> {
        document::same_model_state_key(self, other, limits, cancel, storage)
    }

    pub(crate) fn same_product_key_with_limits(
        &self,
        other: &Self,
        limits: ProbabilityDocumentIoLimits,
        cancel: &Cancel,
        storage: &mut u64,
    ) -> Result<bool, ProbabilityDocumentError> {
        document::same_product_key(self, other, limits, cancel, storage)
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
    pub fn for_model_state(
        binding: Option<&ObjectReference>,
        model_bytes: &[u8],
    ) -> Result<Self, ExactProbabilityGraphError> {
        product_key(binding, model_bytes)
    }

    /// This key with its `on each` instance and activation phase members set
    /// (FR-196): the key of the same model state read as one instance of an
    /// `on each` claim, waiting for or past its first activating position.
    ///
    /// # Errors
    /// A malformed key, the exhausted certificate ceiling or the supplied
    /// cancellation cause.
    pub fn with_activation(
        &self,
        instance: &ObjectReference,
        phase: ActivationPhase,
        limits: ProbabilityDocumentIoLimits,
        cancel: &Cancel,
    ) -> Result<Self, ProbabilityDocumentError> {
        document::activated_product_key(self, instance, phase, limits, cancel)
    }

    /// Set the original instance and phase through the existing activation
    /// encoder, admitting parsing, staging and output against the same caller.
    ///
    /// # Errors
    /// Original cancellation, caller denial, identity ceiling and allocator
    /// causes are retained in the shared model-key error vocabulary.
    #[implements("FR-196-AC-14", "FR-196-AC-28", "FSpec-FR-725-AC-14")]
    pub fn with_activation_with_budget(
        &self,
        instance: &ObjectReference,
        phase: ActivationPhase,
        identity: filament_semantic_value::identity_limits::IdentityLimits,
        budget: &mut dyn fsl_eval::simulation::model::ModelKeyBudget,
        cancel: &Cancel,
    ) -> Result<Self, fsl_eval::simulation::model::ModelKeyError> {
        document::activated_product_key_with_budget(self, instance, phase, identity, budget, cancel)
    }

    /// Attach an original native drawn payload to an ordinary complete key.
    /// All other slots, including an existing reset root, retain their bytes.
    /// The source must have an absent or native tied pending member.
    ///
    /// # Errors
    /// Original caller denial, cancellation, malformed key or pending syntax.
    #[implements("FR-196-AC-25", "FR-196-AC-28", "FSpec-FR-725-AC-14")]
    pub fn with_pending_with_budget(
        &self,
        pending: &[u8],
        identity: filament_semantic_value::identity_limits::IdentityLimits,
        budget: &mut dyn fsl_eval::simulation::model::ModelKeyBudget,
        cancel: &Cancel,
    ) -> Result<Self, fsl_eval::simulation::model::ModelKeyError> {
        document::pending_product_key_with_budget(self, pending, identity, budget, cancel)
    }

    /// Identify the original initial root of a reset-process state.
    /// A single root retains the original eight-member encoding byte for byte.
    /// This operation accepts an ordinary complete key, never an already rooted key.
    ///
    /// # Errors
    /// Refuses an invalid root index or key, and retains the caller's admission
    /// and cancellation failures.
    #[implements("FR-196-AC-18", "FR-196-AC-28", "FSpec-FR-412-AC-41")]
    pub fn with_reset_root_with_budget(
        &self,
        root: u32,
        root_count: usize,
        identity: filament_semantic_value::identity_limits::IdentityLimits,
        budget: &mut dyn fsl_eval::simulation::model::ModelKeyBudget,
        cancel: &Cancel,
    ) -> Result<Self, fsl_eval::simulation::model::ModelKeyError> {
        document::reset_product_key_with_budget(self, root, root_count, identity, budget, cancel)
    }

    /// Construct the unbounded FR-196 key with caller byte/storage admission.
    /// The input is the bare canonical form returned by `ModelSystem::state_key`.
    ///
    /// # Errors
    ///
    /// Malformed/noncanonical input, the actual exhausted certificate ceiling,
    /// or the supplied cancellation cause; no partial key is returned.
    pub fn for_model_state_with_limits(
        binding: Option<&ObjectReference>,
        model_bytes: &[u8],
        limits: ProbabilityDocumentIoLimits,
        cancel: &Cancel,
    ) -> Result<Self, ProbabilityDocumentError> {
        document::model_product_key(binding, model_bytes, None, limits, cancel)
    }

    /// Construct a complete untimed key under the identity owner's byte policy.
    /// The same caller budget admits canonical parsing, staging and output.
    ///
    /// # Errors
    /// Caller denial, cancellation, identity byte or allocator refusal remain
    /// distinct in the model owner's error vocabulary.
    pub fn for_model_state_with_budget(
        binding: Option<&ObjectReference>,
        model_bytes: &[u8],
        identity: filament_semantic_value::identity_limits::IdentityLimits,
        budget: &mut dyn fsl_eval::simulation::model::ModelKeyBudget,
        cancel: &Cancel,
    ) -> Result<Self, fsl_eval::simulation::model::ModelKeyError> {
        document::model_product_key_with_budget(binding, model_bytes, identity, budget, cancel)
    }

    /// Construct a formula product using the parsed complete FR-338 key.
    /// Formula context and state membership still require independent checking.
    ///
    /// # Errors
    ///
    /// The same admission/cancellation refusals as `for_model_state_with_limits`,
    /// or a malformed automaton envelope.
    pub fn for_formula_state(
        binding: Option<&ObjectReference>,
        model_bytes: &[u8],
        monitor: &fsl_eval::automaton::AutomatonStateKey,
        limits: ProbabilityDocumentIoLimits,
        cancel: &Cancel,
    ) -> Result<Self, ProbabilityDocumentError> {
        document::model_product_key(binding, model_bytes, Some(monitor), limits, cancel)
    }

    /// Construct the complete formula key using the raw identity policy and
    /// the caller's cumulative work and storage admission.
    ///
    /// # Errors
    /// Returns the owner's identity/encoding refusal or caller denial. A denied
    /// budget retains the precise caller work/storage/cancellation cause.
    pub fn for_formula_state_with_budget(
        binding: Option<&ObjectReference>,
        model_bytes: &[u8],
        monitor: &fsl_eval::automaton::AutomatonStateKey,
        identity: filament_semantic_value::identity_limits::IdentityLimits,
        budget: &mut dyn fsl_eval::simulation::model::ModelKeyBudget,
        cancel: &Cancel,
    ) -> Result<Self, fsl_eval::simulation::model::ModelKeyError> {
        document::formula_product_key_with_budget(
            binding,
            model_bytes,
            Some(monitor),
            identity,
            budget,
            cancel,
        )
    }
}

/// Whether an `on each` instance still waits for its first activating
/// position or has reached it (FR-196 "Canonical probability product key").
#[derive(Clone, Copy, Debug, Eq, Hash, Ord, PartialEq, PartialOrd)]
pub enum ActivationPhase {
    /// The guard has not yet held for the instance.
    Waiting,
    /// The guard has held at or before this position.
    Active,
}

impl ActivationPhase {
    /// The phase's key spelling.
    pub fn tag(self) -> &'static str {
        match self {
            Self::Waiting => "waiting",
            Self::Active => "active",
        }
    }
}

/// The timed-tail control included in an FR-204 model key.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum DigitalTail {
    /// A state that still admits ordinary discrete operations.
    Running,
    /// A selected idle tail before its first positive delay.
    IdleReady,
    /// A selected idle tail after a positive delay.
    IdleDelayed,
    /// A tail-entry state of a region product (FR-196 "Idle tail"): decided,
    /// valued from its key alone, with no successor.
    IdleEntry,
}

impl DigitalTail {
    fn tag(self) -> &'static str {
        match self {
            Self::Running => "running",
            Self::IdleReady => "idle-ready",
            Self::IdleDelayed => "idle-delayed",
            Self::IdleEntry => "idle-entry",
        }
    }
}

/// One admitted digital clock and its checker-derived cap.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct DigitalClockKey {
    /// The checked declaring type, field and receiver tuple.
    pub identity: Value,
    /// The clock value in digital units.
    pub value: u64,
    /// The checker-derived saturation cap in digital units.
    pub cap: u64,
}

/// A timed deadline clock and its scaled closed bound.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct DigitalDeadlineKey {
    /// The scaled closed deadline bound.
    pub limit: u64,
    /// The current non-resetting deadline clock value.
    pub elapsed: u64,
}

/// The checked semantic components used to encode one digital ProductKey.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct DigitalProductKeyInput {
    /// The checked claim's `over` binding, or `None` when there is no binding.
    pub binding: Option<Value>,
    /// The complete non-clock simulation-state form.
    pub discrete: Value,
    /// FR-196's closed time-unit form.
    pub unit: Value,
    /// The positive canonical digital scale.
    pub scale: u64,
    /// Every admitted clock with its checked identity and cap.
    pub clocks: Vec<DigitalClockKey>,
    /// The timed deadline clock, when the checked claim has a deadline.
    pub deadline: Option<DigitalDeadlineKey>,
    /// TS-5 tail control for the state.
    pub tail: DigitalTail,
    /// The checked claim's monitor state, or `None` when it has no monitor.
    pub monitor: Option<MonitorMember>,
    /// The checked claim's exact measure accumulator, if present.
    pub accumulator: Option<Value>,
    /// The actual pending draw control, if present.
    pub pending: Option<Value>,
    /// An elapsed-time measure clock: its window and its value, `None` before
    /// activation (FR-920). Exclusive with `deadline`.
    pub elapsed: Option<(u64, Option<u64>)>,
    /// A time-window measure's window clock: the scaled horizon `H` and the
    /// clock `w`, at most `H + 1` (FR-920). Exclusive with `deadline` and
    /// `elapsed`.
    pub window: Option<(u64, u64)>,
}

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
    let key = canonical_json(&product).map(ProbabilityProductKey);
    quire_canonical::drop_value(product);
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
            fsl_eval::simulation::EncodingRefusal::Allocation {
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

impl DigitalProductKeyInput {
    /// The members of a digital ProductKey that
    /// [`digital_probability_product_key`] writes back to exactly `key`'s
    /// bytes; `None` for any other key, a region key or one carrying
    /// another key inside its model member included (FR-920).
    #[implements("FR-196-AC-6", "FR-920-AC-13")]
    pub fn read(key: &ProbabilityProductKey) -> Option<Self> {
        let root: Value = serde_json::from_slice(key.as_bytes()).ok()?;
        let input = Self::members(&root);
        quire_canonical::drop_value(root);
        let input = input?;
        let encoded = digital_probability_product_key(input.clone()).ok()?;
        (encoded == *key).then_some(input)
    }

    fn members(root: &Value) -> Option<Self> {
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
        let [digital, discrete, unit, scale, clocks, claim_clock, tail] =
            state.as_array()?.as_slice()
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
        Some(Self {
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
}

fn canonical_json(value: &Value) -> Result<Vec<u8>, ExactProbabilityGraphError> {
    quire_canonical::to_vec(value, quire_canonical::Limits::new(u64::MAX))
        .map_err(|_| ExactProbabilityGraphError::ExpansionRefused)
}

/// The exact rational value certified for one probabilistic product state.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct ExactProbabilityValue {
    /// The complete canonical product-state key.
    pub state: ProbabilityProductKey,
    /// The exact value at that state.
    pub value: Rational,
}

/// An exact-value certificate's state values (FR-201).
///
/// This certificate form does not itself establish graph completeness. The
/// replay facade must re-enumerate the subject and pass that checker-owned
/// graph to the independent checker before accepting the certificate.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct ExactProbabilityCertificate {
    /// One value for every state in the checker-owned graph, in key order.
    pub values: Vec<ExactProbabilityValue>,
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

/// Whether the certified initial value satisfies the checked claim's bound.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum ProbabilityBoundSide {
    /// The value satisfies an authored `>=` bound.
    AtLeast,
    /// The value satisfies an authored `<=` bound.
    AtMost,
}

/// An exact certificate rejection and the first canonical state at fault.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct ProbabilityCertificateRejection {
    /// The failed FR-201 condition.
    pub rule: ProbabilityCertificateRule,
    /// The state or member at which it failed.
    pub at: ProbabilityCertificateLocus,
}

/// The exact-certificate rejection rules implemented by this checker core.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum ProbabilityCertificateRule {
    /// A certificate value does not equal the recomputed Bellman value.
    InequalityFails,
    /// A structurally valid certificate's initial value misses the claim bound.
    ThresholdMissed,
    /// A certificate omits, duplicates, or adds a state value.
    Malformed,
    /// A positive non-target state has no required progress rank.
    RankMissing,
    /// A rank fails its profile's progress or exact-height/debt condition.
    RankBroken,
}

/// The checked component of a conditional probability certificate.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum ProbabilityCertificatePart {
    /// The satisfied-and-activated numerator.
    Numerator,
    /// The activation denominator.
    Denominator,
    /// The original active-history long-run envelope.
    Post,
    /// The proper conditional reset optimum.
    Reset,
}
impl ProbabilityCertificatePart {
    /// Canonical published part spelling.
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::Numerator => "numerator",
            Self::Denominator => "denominator",
            Self::Post => "post",
            Self::Reset => "reset",
        }
    }
}

/// The locus of an exact-certificate rejection.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum ProbabilityCertificateLocus {
    /// A full probabilistic product state key.
    ProductState(ProbabilityProductKey),
    /// A full state key and its failing conditional-certificate component.
    ProductPart {
        /// Complete probabilistic product key.
        key: ProbabilityProductKey,
        /// The independently checked part.
        part: ProbabilityCertificatePart,
    },
    /// A malformed certificate member.
    Member(&'static str),
}

/// Evidence produced only by the independent exact certificate checker.
/// Its checked value cannot be constructed or changed by downstream callers.
///
/// ```compile_fail,E0451
/// use fsl_replay::{ExactProbabilityAcceptance, ProbabilityBoundSide};
/// use filament_exact::{Integer, Rational};
/// let forged = ExactProbabilityAcceptance {
///     value: Rational::from_integer(Integer::from(1_i64)),
///     side: ProbabilityBoundSide::AtLeast,
/// };
/// ```
///
/// ```compile_fail,E0594
/// use fsl_replay::ExactProbabilityAcceptance;
/// use filament_exact::{Integer, Rational};
/// fn alter(accepted: &mut ExactProbabilityAcceptance) {
///     *accepted.value() = Rational::from_integer(Integer::from(1_i64));
/// }
/// ```
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct ExactProbabilityAcceptance {
    // Total admitted initial coverage. None retains the older single-root profiles;
    // a None value in this list is independently proved nonactivation.
    initial_values: Option<CheckedInitialValues>,
    value: Rational,
    side: ProbabilityBoundSide,
    certificate: ExactProbabilityCertificate,
    document: Option<Box<[u8]>>,
    // The FR-1042 side this acceptance certified; absent for an exact value.
    bound: Option<SubsystemBoundKind>,
    // The action the checker selected at each existential state of a bound
    // document, in key order; empty where no existential choice was checked.
    policy: Vec<(ProbabilityProductKey, crate::ProductAction)>,
}

#[derive(Clone, Debug, Eq, PartialEq)]
struct CheckedInitialValues {
    values: Vec<(u32, Option<Rational>)>,
    // The instance each entry of `values` was read for, in the same order.
    bindings: Vec<Option<ObjectReference>>,
    // The `on each` object beside an `over` binding, in the same order.
    instances: Vec<Option<ObjectReference>>,
}

impl ExactProbabilityAcceptance {
    /// Canonical document bytes when this token was produced by the document checker.
    pub fn document(&self) -> Option<&[u8]> {
        self.document.as_deref()
    }
    /// The FR-1042 side (`lower` or `upper`) this acceptance certified, absent
    /// for an exact value.
    pub fn bound(&self) -> Option<SubsystemBoundKind> {
        self.bound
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

    pub(crate) fn initial_values(&self) -> Option<&[(u32, Option<Rational>)]> {
        self.initial_values
            .as_ref()
            .map(|coverage| coverage.values.as_slice())
    }

    pub(crate) fn initial_bindings(&self) -> Option<&[Option<ObjectReference>]> {
        self.initial_values
            .as_ref()
            .map(|coverage| coverage.bindings.as_slice())
    }

    pub(crate) fn initial_instances(&self) -> Option<&[Option<ObjectReference>]> {
        self.initial_values
            .as_ref()
            .map(|coverage| coverage.instances.as_slice())
    }

    pub(crate) fn initial_entries_match(&self, entries: &[crate::ExactEntry]) -> bool {
        let Some(coverage) = &self.initial_values else {
            return true;
        };
        let mut offered = entries.iter();
        for (((initial, value), binding), instance) in coverage
            .values
            .iter()
            .zip(&coverage.bindings)
            .zip(&coverage.instances)
        {
            let Some(value) = value else {
                continue;
            };
            let Some(entry) = offered.next() else {
                return false;
            };
            if entry.initial != *initial
                || entry.binding != *binding
                || entry.instance != *instance
                || entry.extremum.is_some()
                || !matches!(&entry.value, crate::ExactOrBounds::Exact { value: offered } if offered.value() == value)
            {
                return false;
            }
        }
        offered.next().is_none()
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
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum ExactProbabilityCertificateCheck {
    /// Every value matches the independently evaluated graph and the initial
    /// value satisfies the claim bound.
    Accepted(ExactProbabilityAcceptance),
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

/// Why the exact Bellman-check core could not check a graph.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum ExactProbabilityGraphError {
    /// The original native construction failed physically.
    NativeConstruction(fsl_eval::simulation::ExpansionStop),
    /// The caller cancelled the check, retaining its original cause.
    Cancelled(CancelCause),
    /// A listed successor has no state in the checker graph.
    MissingSuccessor,
    /// The graph's edge count exceeds the representable in-memory state count.
    TooManyEdges,
    /// The graph is cyclic; cyclic certificates require the later
    /// unbounded-certificate checking path.
    Cycle,
    /// The checker-side model expansion was undecided or refused.
    ExpansionRefused,
    /// The checker-side graph exceeded its configured state bound.
    LimitReached,
    /// The checker-side graph exceeded its configured edge bound.
    EdgeLimitReached,
    /// The model API exposed a draw that was not a single-state probability.
    UnsupportedDraw,
    /// A digital key contains an invalid or inconsistent timed component.
    InvalidDigitalKey,
    /// The model has no single initial state; this slice checks exactly one.
    UnsupportedInitial,
    /// `claim_binding` over a subject with an empty `initial` list: the
    /// instancing outcome, not an unsupported binding (FR-201 "Instancing
    /// outcomes").
    NoInitialState,
    /// `claim_binding` over a subject with an initial state and no admitted
    /// instance: the instancing outcome, not an unsupported binding.
    NoInstance,
    /// Records of the subject type one key as two object types:
    /// `invalid_runtime_input/conflicting-identity`, a refusal.
    ConflictingIdentity,
    /// The subject's `over` universe is unbounded: the claim requires a bound.
    RequiresBound,
    /// Classifying the subject's extent reached its node-count stage limit.
    ExtentLimit,
    /// The bounded-claim monitor reached its state limit
    /// (`max_automaton_states`).
    AutomatonStateLimit {
        /// The limit that was reached.
        limit: u64,
    },
    /// The claim's `over` parameter has not exactly one instance in the
    /// subject; this slice checks one binding.
    UnsupportedBinding,
    /// No unique checked claim has the requested complete obligation identity.
    ClaimNotBound,
    /// A checked claim's occurrence ordinal exceeds O-09's `u32` field.
    ClaimIdentity(fsl_package::ObligationIdentityError),
    /// The bound claim is not an unbounded `eventually` reachability claim,
    /// the only form this bounded slice checks.
    UnsupportedClaimForm,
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
    stop_at_target: bool,
    visit: &mut impl FnMut(&ProbabilityProductKey, &ModelSimState),
    failure: &mut impl FnMut(crate::ExactProbBuildIssue),
) -> Result<CheckerGraph, ExactProbabilityGraphError> {
    let key_of = |state: &ModelSimState| {
        let (model_bytes, _) = system
            .state_key(
                state,
                filament_semantic_value::identity_limits::IdentityLimits::default(),
            )
            .map_err(|_| ExactProbabilityGraphError::ExpansionRefused)?;
        product_key(binding, &model_bytes)
    };
    enumerate_model_graph_with_keys(
        system,
        Some(target),
        binding,
        workload,
        max_states,
        max_edges,
        cancel,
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
        .try_initial()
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
                .state_predicates_with_cancel(&state, &[(target, binding)], cancel)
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
                    failure(crate::ExactProbBuildIssue::Predicate(outcome));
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
                    if probability == rational(0) {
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

fn product_key(
    binding: Option<&ObjectReference>,
    model_bytes: &[u8],
) -> Result<ProbabilityProductKey, ExactProbabilityGraphError> {
    ProbabilityProductKey::for_model_state_with_limits(
        binding,
        model_bytes,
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
    failure: &mut impl FnMut(crate::ExactProbBuildIssue),
) -> Result<Vec<ModelDistribution>, ExactProbabilityGraphError> {
    model_distributions_observing(
        system,
        state,
        workload,
        cancel,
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
        let result = system.weighted_steps_with_cancel(state, workload, cancel);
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
    let result = system.actions_with_cancel(state, cancel);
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
    admission: &mut ProbabilityKeyAdmission<'_>,
    cancel: &Cancel,
) -> Result<Vec<ModelDistribution>, ProbabilityDocumentError> {
    if let Some(workload) = workload {
        let steps = system
            .weighted_steps_with_budget(state, workload, identity, admission, cancel)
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
        .actions_with_budget(state, identity, admission, cancel)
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
            if draw.probability == rational(0) {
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

fn claim_workload<'a>(
    system: &ModelSystem<'a>,
    claim: &CheckedProbabilisticClaim,
) -> Result<Option<&'a Workload>, ExactProbabilityGraphError> {
    match &claim.scheduler {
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
                package.is_some_and(|package| claim.subject.owns(workload.model(), package))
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
) -> Result<ExactProbabilityCertificateCheck, ExactProbabilityGraphError> {
    let graph = enumerate_model_graph(
        system,
        target,
        binding,
        workload,
        max_states,
        max_edges,
        cancel,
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
    )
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
    max_states: usize,
    max_edges: usize,
    cancel: &Cancel,
) -> Result<ExactProbabilityCertificateCheck, ExactProbabilityGraphError> {
    if !claims_match_evaluator(system, claims) {
        return Err(ExactProbabilityGraphError::ClaimNotBound);
    }
    let claim = bind_claim(claims, item, cancel)?;
    // The instancing outcomes come before the claim form is admitted.
    if let Some(outcome) = instancing_outcome(system, claim)? {
        return Ok(outcome);
    }
    let ProbForm::Reach {
        bound,
        target: ReachTarget::Eventually(predicate),
    } = &claim.form
    else {
        return Err(ExactProbabilityGraphError::UnsupportedClaimForm);
    };
    let objective = claim_objective(&claim.scheduler, bound);
    let instance = claim_binding(system, claim)?;
    check_model_exact_reachability(
        system,
        predicate,
        instance.as_ref().map(|bound| &bound.reference),
        claim_workload(system, claim)?,
        certificate,
        objective,
        bound,
        (max_states, max_edges),
        cancel,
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
    claim: &CheckedProbabilisticClaim,
) -> Result<ObligationIdentity, ExactProbabilityGraphError> {
    let occurrence = claim
        .occurrence()
        .ok_or(ExactProbabilityGraphError::ClaimNotBound)?;
    // The checker derives the identity with its own code (FR-282): the
    // claim's node and ordinal, no owning model, and a typed refusal for an
    // ordinal that does not fit.
    let ordinal = occurrence.origin().ordinal();
    let ordinal = u32::try_from(ordinal).map_err(|_| {
        ExactProbabilityGraphError::ClaimIdentity(
            fsl_package::ObligationIdentityError::ClaimOrdinalOutOfRange { ordinal },
        )
    })?;
    Ok(ObligationIdentity::new(
        occurrence.node().clone(),
        None,
        ordinal,
    ))
}

fn bind_claim<'a>(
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
            && (&probabilistic_claim_identity(claim)? != item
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
pub fn claim_binding(
    system: &ModelSystem<'_>,
    claim: &CheckedProbabilisticClaim,
) -> Result<Option<ClaimBinding>, ExactProbabilityGraphError> {
    let mut bindings = claim_bindings(system, claim)?;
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
) -> Result<Vec<ClaimBinding>, ExactProbabilityGraphError> {
    let Some(over) = &claim.over else {
        return Ok(Vec::new());
    };
    let filament_exact::ValueType::Reference(object) = &over.value_type else {
        return Err(ExactProbabilityGraphError::UnsupportedBinding);
    };
    let instances = system
        .claim_instances(&over.value_type)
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
    instances
        .as_slice()
        .iter()
        .map(|instance| {
            let reference = system
                .written_reference(object.clone(), instance)
                .map_err(|_| ExactProbabilityGraphError::ExpansionRefused)?;
            Ok(ClaimBinding {
                instance: instance.clone(),
                reference,
            })
        })
        .collect()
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
) -> Result<Option<ExactProbabilityCertificateCheck>, ExactProbabilityGraphError> {
    use fsl_eval::simulation::model::NoClaimInstances;
    let each = match &claim.activation {
        fsl_semantics::check::ClaimActivation::Each { value_type, .. } => Some(&**value_type),
        _ => None,
    };
    let mut no_initial = false;
    let mut no_instance = false;
    let mut typed = false;
    // A required bound of any of the claim's types precedes every other
    // outcome of any of them.
    for value_type in claim.over.iter().map(|over| &over.value_type).chain(each) {
        if let filament_exact::ValueType::Reference(object) = value_type {
            system
                .check_parameter_bound(object)
                .map_err(instance_graph_error)?;
        }
    }
    for value_type in claim.over.iter().map(|over| &over.value_type).chain(each) {
        typed = true;
        match system.claim_instances(value_type) {
            Ok(_) => {}
            Err(NoClaimInstances::NotSimulated(error)) => return Err(instance_graph_error(error)),
            Err(NoClaimInstances::NoInitialState) => no_initial = true,
            Err(NoClaimInstances::NoInstance) => no_instance = true,
        }
    }
    // A claim over no object type has no instance to miss, only an initial state.
    if !typed {
        no_initial = system.initial_iter().next().is_none();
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
#[derive(Clone, Debug)]
struct ProbabilityEdge {
    target: ProbabilityProductKey,
    probability: Rational,
}

/// One action's probabilistic successors.
type ProbabilityChoice = Vec<ProbabilityEdge>;
type ModelDistribution = (Option<crate::Schedule>, Vec<(Rational, ModelSimState)>);

/// One checker-enumerated state. This type is private so an eventual replay
/// facade owns graph construction instead of trusting solver data.
#[derive(Clone, Debug)]
struct CheckerState {
    terminal: Option<bool>,
    choices: Vec<ProbabilityChoice>,
}

/// The graph produced by a checker-side enumerator.
#[derive(Clone, Debug)]
struct CheckerGraph {
    initial: ProbabilityProductKey,
    initial_states: Vec<ProbabilityProductKey>,
    states: BTreeMap<ProbabilityProductKey, CheckerState>,
    /// Canonical action aliases for choices at timed mixed given/free races.
    /// Other checker graphs leave this empty.
    scheduler_actions: BTreeMap<ProbabilityProductKey, Vec<Vec<crate::ProductAction>>>,
    actions_by_state: Option<BTreeMap<ProbabilityProductKey, Vec<Option<crate::Schedule>>>>,
}

/// Which pass of [`bottom_components`] a charged step belongs to.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
enum ComponentPass {
    /// The first, finishing-order depth-first search.
    Order,
    /// Component assignment over predecessors and the closedness check.
    Assign,
}

/// The strongly connected components of a checker-built graph, by iterative
/// Kosaraju: each node's component, the components in assignment order, and
/// whether each is closed (a bottom component). Neither recursion depth nor a
/// producer's component labels enter. `tick` is charged once per stack step,
/// assigned node, predecessor edge and successor edge.
#[allow(clippy::type_complexity)]
fn bottom_components(
    edges: &[Vec<usize>],
    reverse: &[Vec<usize>],
    tick: &mut impl FnMut(ComponentPass) -> Result<(), ProbabilityDocumentError>,
) -> Result<(Vec<usize>, Vec<Vec<usize>>, Vec<bool>), ProbabilityDocumentError> {
    let count = edges.len();
    let mut seen = vec![false; count];
    let mut order = Vec::new();
    for start in 0..count {
        if seen[start] {
            continue;
        }
        seen[start] = true;
        let mut stack = vec![(start, 0)];
        while let Some((state, offset)) = stack.last_mut() {
            tick(ComponentPass::Order)?;
            if let Some(&next) = edges[*state].get(*offset) {
                *offset += 1;
                if !seen[next] {
                    seen[next] = true;
                    stack.push((next, 0));
                }
            } else {
                let (state, _) = stack.pop().ok_or(ProbabilityDocumentError::Malformed)?;
                order.push(state);
            }
        }
    }
    let mut component_of = vec![usize::MAX; count];
    let mut components = Vec::new();
    for start in order.into_iter().rev() {
        if component_of[start] != usize::MAX {
            continue;
        }
        let index = components.len();
        let mut component = Vec::new();
        let mut stack = vec![start];
        component_of[start] = index;
        while let Some(state) = stack.pop() {
            tick(ComponentPass::Assign)?;
            component.push(state);
            for &next in reverse
                .get(state)
                .ok_or(ProbabilityDocumentError::Malformed)?
            {
                tick(ComponentPass::Assign)?;
                if component_of[next] == usize::MAX {
                    component_of[next] = index;
                    stack.push(next);
                }
            }
        }
        components.push(component);
    }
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
    let zero = rational(0);
    let mut indegree = BTreeMap::new();
    for key in graph.states.keys() {
        poll_cancel(cancel)?;
        indegree.insert(key.clone(), 0_usize);
    }
    for state in graph.states.values() {
        for edge in state.choices.iter().flatten() {
            poll_cancel(cancel)?;
            if edge.probability == zero {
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
            if edge.probability == zero {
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
/// `fsl-analyze`. Under [`GraphCycles::Reject`] a cyclic graph is an error.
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
) -> Result<ExactProbabilityCertificateCheck, ExactProbabilityGraphError> {
    check_reachability_values(
        graph,
        certificate,
        objective,
        bound,
        cycles,
        ValueRelation::Exact,
        cancel,
        &mut GraphWork::default(),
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
    fn holds(self, certified: &Rational, actual: &Rational) -> bool {
        match self {
            Self::Exact => certified == actual,
            Self::Lower(_) => certified <= actual,
            Self::Upper(_) => certified >= actual,
        }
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

/// The checker's work meter for the graph passes of a cyclic check. The
/// default charges nothing, for a caller that holds no meter.
#[derive(Default)]
struct GraphWork<'a> {
    meter: Option<&'a mut filament_exact::Meter>,
    /// The meter's refusal, once a charge stopped a pass: the caller reports
    /// it in place of the pass's `LimitReached`.
    spent: Option<Box<filament_exact::Incomplete>>,
}

impl<'a> GraphWork<'a> {
    fn metered(meter: &'a mut filament_exact::Meter) -> Self {
        Self {
            meter: Some(meter),
            spent: None,
        }
    }

    /// Charge the `edges` a pass reads.
    fn charge(&mut self, cancel: &Cancel, edges: usize) -> Result<(), ExactProbabilityGraphError> {
        let Some(meter) = self.meter.as_deref_mut() else {
            return Ok(());
        };
        let units = u64::try_from(edges).unwrap_or(u64::MAX);
        let charge = filament_exact::Charge::new(filament_exact::ChargePoint::GraphEdge)
            .work(filament_exact::Integer::from(units));
        meter
            .charge(charge)
            .map_err(|error| match cancel.tripped() {
                Some(cause) => ExactProbabilityGraphError::Cancelled(cause),
                None => {
                    self.spent = Some(Box::new(error));
                    ExactProbabilityGraphError::LimitReached
                }
            })
    }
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
    work: &mut GraphWork<'_>,
) -> Result<Result<Rational, ProbabilityProductKey>, ExactProbabilityGraphError> {
    poll_cancel(cancel)?;
    let zero = rational(0);
    let one = rational(1);
    let member_set = members.iter().collect::<BTreeSet<_>>();
    let mut exit_values = Vec::new();
    for key in members {
        let Some(state) = graph.states.get(key) else {
            return Ok(Err(key.clone()));
        };
        for choice in &state.choices {
            poll_cancel(cancel)?;
            work.charge(cancel, choice.len())?;
            let mut mass = zero.clone();
            let mut internal = zero.clone();
            let mut outside = zero.clone();
            for edge in choice {
                poll_cancel(cancel)?;
                if edge.probability < zero {
                    return Ok(Err(key.clone()));
                }
                if edge.probability == zero {
                    continue;
                }
                let Some(successor) = values.get(&edge.target) else {
                    return Ok(Err(key.clone()));
                };
                mass = mass.add(&edge.probability);
                if member_set.contains(&edge.target) {
                    internal = internal.add(&edge.probability);
                } else {
                    outside = outside.add(&edge.probability.mul(successor));
                }
            }
            if mass != one {
                return Ok(Err(key.clone()));
            }
            let denominator = one.sub(&internal);
            if !denominator.is_zero() {
                if let Some(value) = outside.div(&denominator) {
                    exit_values.push(value);
                }
            }
        }
    }
    let best = match objective {
        ProbabilityObjective::Minimum => exit_values.into_iter().min(),
        ProbabilityObjective::Maximum => exit_values.into_iter().max(),
        ProbabilityObjective::Workload
        | ProbabilityObjective::WorkloadMinimum
        | ProbabilityObjective::WorkloadMaximum => {
            return Err(ExactProbabilityGraphError::UnsupportedClaimForm);
        }
    };
    Ok(Ok(best.unwrap_or(zero)))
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
    work: &mut GraphWork<'_>,
) -> Result<Option<ProbabilityProductKey>, ExactProbabilityGraphError> {
    let zero = rational(0);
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
                if edge.probability <= zero {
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
    work: &mut GraphWork<'_>,
) -> Result<ExactProbabilityCertificateCheck, ExactProbabilityGraphError> {
    poll_cancel(cancel)?;
    if relation.misplaced(bound) {
        return Ok(misplaced_kind());
    }
    let values = match certificate_values(graph, certificate, cancel, false)? {
        CertificateValues::Complete(values) => values,
        CertificateValues::Partial { .. } => {
            return Err(ExactProbabilityGraphError::ExpansionRefused)
        }
        CertificateValues::Rejected(rejection) => {
            return Ok(ExactProbabilityCertificateCheck::Rejected(rejection));
        }
    };
    let zero = rational(0);
    let one = rational(1);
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
            if !values
                .get(key)
                .is_some_and(|certified| relation.holds(certified, &actual))
            {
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
                one.clone()
            } else {
                zero.clone()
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
            let mut choice_values = Vec::with_capacity(state.choices.len());
            for choice in &state.choices {
                poll_cancel(cancel)?;
                let mut mass = zero.clone();
                let mut value = zero.clone();
                for edge in choice {
                    poll_cancel(cancel)?;
                    if edge.probability < zero {
                        return Ok(rejected(
                            ProbabilityCertificateRule::InequalityFails,
                            key.clone(),
                        ));
                    }
                    if edge.probability == zero {
                        continue;
                    }
                    let Some(successor) = values.get(&edge.target) else {
                        return Ok(rejected(
                            ProbabilityCertificateRule::InequalityFails,
                            key.clone(),
                        ));
                    };
                    mass = mass.add(&edge.probability);
                    value = value.add(&edge.probability.mul(successor));
                }
                if mass != one {
                    return Ok(rejected(
                        ProbabilityCertificateRule::InequalityFails,
                        key.clone(),
                    ));
                }
                choice_values.push(value);
            }
            match objective {
                ProbabilityObjective::Minimum => choice_values.into_iter().min(),
                ProbabilityObjective::Maximum => choice_values.into_iter().max(),
                ProbabilityObjective::Workload
                | ProbabilityObjective::WorkloadMinimum
                | ProbabilityObjective::WorkloadMaximum => choice_values.into_iter().next(),
            }
            .unwrap_or_else(|| zero.clone())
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
        if !state_relation.holds(certified, &actual) {
            return Ok(rejected(
                ProbabilityCertificateRule::InequalityFails,
                key.clone(),
            ));
        }
    }

    let initial_key = graph
        .initial_states
        .iter()
        .filter_map(|key| values.get(key).map(|value| (key, value)))
        .reduce(|left, right| match bound {
            Bound::AtLeast(_) => {
                if left.1 <= right.1 {
                    left
                } else {
                    right
                }
            }
            Bound::AtMost(_) => {
                if left.1 >= right.1 {
                    left
                } else {
                    right
                }
            }
        })
        .ok_or(ExactProbabilityGraphError::NoInitialState)?;
    let (initial_key, initial) = initial_key;
    let meets_bound = !relation.tests_threshold()
        || match bound {
            Bound::AtLeast(threshold) => initial >= threshold,
            Bound::AtMost(threshold) => initial <= threshold,
        };
    if !meets_bound {
        return Ok(rejected(
            ProbabilityCertificateRule::ThresholdMissed,
            initial_key.clone(),
        ));
    }
    poll_cancel(cancel)?;
    Ok(ExactProbabilityCertificateCheck::Accepted(
        ExactProbabilityAcceptance {
            initial_values: None,
            bound: None,
            policy: Vec::new(),
            document: None,
            value: initial.clone(),
            certificate: certificate.clone(),
            side: match bound {
                Bound::AtLeast(_) => ProbabilityBoundSide::AtLeast,
                Bound::AtMost(_) => ProbabilityBoundSide::AtMost,
            },
        },
    ))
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
    work: &mut GraphWork<'_>,
) -> Result<ExactProbabilityCertificateCheck, ExactProbabilityGraphError> {
    poll_cancel(cancel)?;
    let values = match certificate_values(graph, certificate, cancel, false)? {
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
            if !values
                .get(key)
                .is_some_and(|certified| relation.holds(certified, &actual))
            {
                return Ok(rejected(
                    ProbabilityCertificateRule::InequalityFails,
                    key.clone(),
                ));
            }
            collapsed.insert(key);
        }
    }
    let zero = rational(0);
    let one = rational(1);
    for (key, state) in &graph.states {
        poll_cancel(cancel)?;
        if collapsed.contains(key) {
            continue;
        }
        let actual = if state.terminal.is_some() {
            rewards.get(key).cloned().unwrap_or_else(|| zero.clone())
        } else {
            let Some((best, _)) = choice_values(state, &values, objective, &zero, &one, cancel)?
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
        let sound = match reading {
            RewardValues::Exact => certified.is_some_and(|value| relation.holds(value, &actual)),
            RewardValues::StrictUpper => certified.is_some_and(|value| *value >= actual),
        };
        if !sound {
            return Ok(rejected(
                ProbabilityCertificateRule::InequalityFails,
                key.clone(),
            ));
        }
    }
    let (initial_key, initial) = graph
        .initial_states
        .iter()
        .filter_map(|key| values.get(key).map(|value| (key, value)))
        .reduce(|left, right| match bound {
            Bound::AtLeast(_) => {
                if left.1 <= right.1 {
                    left
                } else {
                    right
                }
            }
            Bound::AtMost(_) => {
                if left.1 >= right.1 {
                    left
                } else {
                    right
                }
            }
        })
        .ok_or(ExactProbabilityGraphError::NoInitialState)?;
    let initial_key = initial_key.clone();
    let meets_bound = match (bound, reading) {
        (Bound::AtLeast(threshold), RewardValues::Exact) => initial >= threshold,
        (Bound::AtMost(threshold), RewardValues::Exact) => initial <= threshold,
        (Bound::AtMost(threshold), RewardValues::StrictUpper) => initial < threshold,
        // An upper certificate cannot prove a lower bound.
        (Bound::AtLeast(_), RewardValues::StrictUpper) => {
            return Err(ExactProbabilityGraphError::UnsupportedClaimForm);
        }
    };
    let accepted = |value: &Rational| {
        Ok(ExactProbabilityCertificateCheck::Accepted(
            ExactProbabilityAcceptance {
                initial_values: None,
                bound: None,
                policy: Vec::new(),
                document: None,
                value: value.clone(),
                certificate: certificate.clone(),
                side,
            },
        ))
    };
    if meets_bound || !relation.tests_threshold() {
        return accepted(initial);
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
            let Some((_, each)) = choice_values(state, &values, objective, &zero, &one, cancel)?
            else {
                continue;
            };
            for (choice, value) in state.choices.iter().zip(each) {
                if &value != own {
                    continue;
                }
                for edge in choice {
                    if edge.probability != zero && seen.insert(edge.target.clone()) {
                        next.insert(edge.target.clone());
                    }
                }
            }
        }
        layer = next;
    }
    accepted(initial)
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
) -> Result<Option<(Rational, Vec<Rational>)>, ExactProbabilityGraphError> {
    if state.choices.is_empty() {
        return Ok(None);
    }
    let mut each = Vec::with_capacity(state.choices.len());
    for choice in &state.choices {
        poll_cancel(cancel)?;
        let mut mass = zero.clone();
        let mut value = zero.clone();
        for edge in choice {
            poll_cancel(cancel)?;
            if edge.probability < *zero {
                return Ok(None);
            }
            if edge.probability == *zero {
                continue;
            }
            let Some(successor) = values.get(&edge.target) else {
                return Ok(None);
            };
            mass = mass.add(&edge.probability);
            value = value.add(&edge.probability.mul(successor));
        }
        if mass != *one {
            return Ok(None);
        }
        each.push(value);
    }
    let best = match objective {
        ProbabilityObjective::Minimum => each.iter().min(),
        ProbabilityObjective::Maximum => each.iter().max(),
        ProbabilityObjective::Workload if each.len() == 1 => each.first(),
        ProbabilityObjective::Workload => {
            return Err(ExactProbabilityGraphError::UnsupportedClaimForm);
        }
        ProbabilityObjective::WorkloadMinimum | ProbabilityObjective::WorkloadMaximum => {
            return Err(ExactProbabilityGraphError::UnsupportedClaimForm);
        }
    };
    Ok(best.cloned().map(|best| (best, each)))
}

enum CertificateValues {
    Complete(BTreeMap<ProbabilityProductKey, Rational>),
    Partial {
        values: BTreeMap<ProbabilityProductKey, Rational>,
        named: BTreeSet<ProbabilityProductKey>,
    },
    Rejected(ProbabilityCertificateRejection),
}

fn certificate_values(
    graph: &CheckerGraph,
    certificate: &ExactProbabilityCertificate,
    cancel: &Cancel,
    allow_partial_lower: bool,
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
        if values
            .insert(entry.state.clone(), entry.value.clone())
            .is_some()
        {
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
        if !values.contains_key(&graph.initial) {
            return Ok(CertificateValues::Rejected(
                ProbabilityCertificateRejection {
                    rule: ProbabilityCertificateRule::Malformed,
                    at: ProbabilityCertificateLocus::Member("values"),
                },
            ));
        }
        let named = values.keys().cloned().collect::<BTreeSet<_>>();
        for key in graph.states.keys() {
            values
                .entry(key.clone())
                .or_insert_with(|| Rational::from_integer(0_i64.into()));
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
    work: &mut GraphWork<'_>,
) -> Result<Vec<(ComponentKind, Vec<ProbabilityProductKey>)>, ExactProbabilityGraphError> {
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
                let inside = choice
                    .iter()
                    .filter(|edge| edge.probability > rational(0))
                    .all(|edge| set.contains(&edge.target));
                if !inside {
                    continue;
                }
                for edge in choice.iter().filter(|edge| edge.probability > rational(0)) {
                    if let Some(to) = index.get(&edge.target) {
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
    work: &mut GraphWork<'_>,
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
    work: &mut GraphWork<'_>,
) -> Result<Vec<Vec<ProbabilityProductKey>>, ExactProbabilityGraphError> {
    let keys = graph.states.keys().cloned().collect::<Vec<_>>();
    let indices = keys
        .iter()
        .enumerate()
        .map(|(index, key)| (key.clone(), index))
        .collect::<BTreeMap<_, _>>();
    let mut pending = vec![(0..keys.len()).collect::<BTreeSet<_>>()];
    let mut result: Vec<Vec<ProbabilityProductKey>> = Vec::new();
    let zero = rational(0);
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
                        &candidate,
                        &indices,
                        &zero,
                        kind,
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
                    &candidate,
                    &indices,
                    &zero,
                    kind,
                )? {
                    continue;
                }
                for edge in choice.iter().filter(|edge| edge.probability > zero) {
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

fn internal_nonprogressive_choice(
    source: &ProbabilityProductKey,
    choice: &ProbabilityChoice,
    costs: Option<&[Rational]>,
    candidate: &BTreeSet<usize>,
    indices: &BTreeMap<ProbabilityProductKey, usize>,
    zero: &Rational,
    kind: ComponentKind,
) -> Result<bool, ExactProbabilityGraphError> {
    let mut has_support = false;
    let clocks = timed_clock_count(source);
    let has_deadline = timed_has_deadline(source);
    let mut positive_cost = false;
    for (edge_index, edge) in choice.iter().enumerate() {
        if edge.probability <= *zero {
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

fn restricted_components(
    allowed: &BTreeSet<usize>,
    adjacency: &[Vec<usize>],
    reverse: &[Vec<usize>],
    cancel: &Cancel,
) -> Result<Vec<BTreeSet<usize>>, ExactProbabilityGraphError> {
    let mut visited = vec![false; adjacency.len()];
    let mut order = Vec::with_capacity(allowed.len());
    for root in allowed {
        poll_cancel(cancel)?;
        if visited.get(*root).copied().unwrap_or(true) {
            continue;
        }
        if let Some(slot) = visited.get_mut(*root) {
            *slot = true;
        }
        let mut work = vec![(*root, 0_usize)];
        while let Some((state, cursor)) = work.pop() {
            poll_cancel(cancel)?;
            let successors = adjacency
                .get(state)
                .ok_or(ExactProbabilityGraphError::MissingSuccessor)?;
            if let Some(target) = successors.get(cursor).copied() {
                work.push((state, cursor + 1));
                if allowed.contains(&target) && !visited[target] {
                    visited[target] = true;
                    work.push((target, 0));
                }
            } else {
                order.push(state);
            }
        }
    }
    visited.fill(false);
    let mut components = Vec::new();
    for root in order.into_iter().rev() {
        poll_cancel(cancel)?;
        if visited[root] {
            continue;
        }
        visited[root] = true;
        let mut component = BTreeSet::new();
        let mut work = vec![root];
        while let Some(state) = work.pop() {
            poll_cancel(cancel)?;
            component.insert(state);
            for predecessor in reverse
                .get(state)
                .ok_or(ExactProbabilityGraphError::MissingSuccessor)?
            {
                if allowed.contains(predecessor) && !visited[*predecessor] {
                    visited[*predecessor] = true;
                    work.push(*predecessor);
                }
            }
        }
        components.push(component);
    }
    Ok(components)
}

fn poll_cancel(cancel: &Cancel) -> Result<(), ExactProbabilityGraphError> {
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

fn rational(value: i64) -> Rational {
    Rational::from_integer(Integer::from(value))
}

#[cfg(test)]
mod deep_monitor_tests;

#[cfg(test)]
mod tests {
    use super::*;
    use ix_trace_rs::trace;

    #[trace("FR-203-AC-12")]
    #[test]
    fn checked_mixed_initial_entries_reject_missing_duplicate_and_nonactivation_values() {
        let value = Rational::new(Integer::from(3_i64), Integer::from(4_i64)).unwrap();
        let accepted = ExactProbabilityAcceptance {
            value: value.clone(),
            side: ProbabilityBoundSide::AtMost,
            certificate: ExactProbabilityCertificate { values: Vec::new() },
            document: None,
            bound: None,
            policy: Vec::new(),
            initial_values: Some(CheckedInitialValues {
                values: vec![(0, None), (1, Some(value.clone()))],
                bindings: vec![None, None],
                instances: vec![None, None],
            }),
        };
        let entry = crate::ExactEntry {
            initial: 1,
            instance: None,
            binding: None,
            value: crate::ExactOrBounds::Exact {
                value: crate::ExactRational::new(value),
            },
            extremum: None,
        };
        assert!(accepted.initial_entries_match(std::slice::from_ref(&entry)));
        assert!(!accepted.initial_entries_match(&[]));
        assert!(!accepted.initial_entries_match(&[entry.clone(), entry.clone()]));
        let mut nonactivating = entry;
        nonactivating.initial = 0;
        assert!(!accepted.initial_entries_match(&[nonactivating]));
        let check = ExactProbabilityCertificateCheck::Accepted(accepted);
        assert!(crate::TerminalRecord::proved_by_exact_certificate(
            fsl_foundation::RequestIndex::new(0),
            fsl_foundation::BackendId::new("en-5"),
            &check,
            None,
            None
        )
        .is_some());
        assert!(crate::TerminalRecord::proved_by_exact_certificate(
            fsl_foundation::RequestIndex::new(0),
            fsl_foundation::BackendId::new("en-5"),
            &check,
            Some(crate::Extremum::Min),
            None
        )
        .is_none());
    }

    fn key(value: u8) -> ProbabilityProductKey {
        ProbabilityProductKey(vec![value])
    }

    fn edge(target: u8, numerator: i64, denominator: i64) -> ProbabilityEdge {
        ProbabilityEdge {
            target: key(target),
            probability: Rational::new(Integer::from(numerator), Integer::from(denominator))
                .expect("nonzero denominator"),
        }
    }

    fn graph() -> CheckerGraph {
        let initial = key(0);
        let mut states = BTreeMap::new();
        states.insert(
            initial.clone(),
            CheckerState {
                terminal: None,
                choices: vec![
                    vec![edge(1, 4, 5), edge(2, 1, 5)],
                    vec![edge(1, 9, 10), edge(2, 1, 10)],
                ],
            },
        );
        states.insert(
            key(1),
            CheckerState {
                terminal: Some(true),
                choices: Vec::new(),
            },
        );
        states.insert(
            key(2),
            CheckerState {
                terminal: Some(false),
                choices: Vec::new(),
            },
        );
        CheckerGraph {
            initial_states: vec![initial.clone()],
            initial,
            states,
            scheduler_actions: Default::default(),
            actions_by_state: None,
        }
    }

    #[trace("FR-203-AC-23")]
    #[test]
    fn exact_reachability_checks_every_initial_root_and_its_claim_extremum() {
        let mut graph = graph();
        let second_initial = key(3);
        graph.states.insert(
            second_initial.clone(),
            CheckerState {
                terminal: Some(true),
                choices: Vec::new(),
            },
        );
        graph.initial_states.push(second_initial.clone());
        let fraction = |numerator: i64, denominator: i64| {
            Rational::new(Integer::from(numerator), Integer::from(denominator))
                .expect("nonzero denominator")
        };
        let certificate = |first: i64| ExactProbabilityCertificate {
            values: vec![
                ExactProbabilityValue {
                    state: key(0),
                    value: fraction(first, if first == 4 { 5 } else { 10 }),
                },
                ExactProbabilityValue {
                    state: key(1),
                    value: rational(1),
                },
                ExactProbabilityValue {
                    state: key(2),
                    value: rational(0),
                },
                ExactProbabilityValue {
                    state: second_initial.clone(),
                    value: rational(1),
                },
            ],
        };
        let check = |objective, bound, values| {
            check_exact_reachability(
                &graph,
                &values,
                objective,
                &bound,
                GraphCycles::Reject,
                &Cancel::new(),
            )
            .expect("the checker evaluates every root")
        };
        assert!(matches!(
            check(
                ProbabilityObjective::Minimum,
                Bound::AtLeast(fraction(4, 5)),
                certificate(4),
            ),
            ExactProbabilityCertificateCheck::Accepted(_)
        ));
        assert!(matches!(
            check(
                ProbabilityObjective::Maximum,
                Bound::AtMost(rational(1)),
                certificate(9),
            ),
            ExactProbabilityCertificateCheck::Accepted(_)
        ));
        assert!(matches!(
            check(
                ProbabilityObjective::Minimum,
                Bound::AtLeast(fraction(9, 10)),
                certificate(4),
            ),
            ExactProbabilityCertificateCheck::Rejected(_)
        ));
        assert!(matches!(
            check(
                ProbabilityObjective::Maximum,
                Bound::AtMost(fraction(9, 10)),
                certificate(9),
            ),
            ExactProbabilityCertificateCheck::Rejected(rejection)
                if rejection.at == ProbabilityCertificateLocus::ProductState(second_initial)
        ));
    }

    fn zero_time_mec_graph() -> CheckerGraph {
        let initial = key(0);
        let accepted = key(1);
        let rejected = key(2);
        let mut states = BTreeMap::new();
        states.insert(
            initial.clone(),
            CheckerState {
                terminal: None,
                choices: vec![
                    vec![edge(0, 1, 1)],
                    vec![edge(1, 1, 1)],
                    vec![edge(2, 1, 1)],
                ],
            },
        );
        states.insert(
            accepted,
            CheckerState {
                terminal: Some(true),
                choices: Vec::new(),
            },
        );
        states.insert(
            rejected,
            CheckerState {
                terminal: Some(false),
                choices: Vec::new(),
            },
        );
        CheckerGraph {
            initial_states: vec![initial.clone()],
            initial,
            states,
            scheduler_actions: Default::default(),
            actions_by_state: None,
        }
    }

    fn zero_time_mec_certificate(initial: i64) -> ExactProbabilityCertificate {
        ExactProbabilityCertificate {
            values: vec![
                ExactProbabilityValue {
                    state: key(0),
                    value: rational(initial),
                },
                ExactProbabilityValue {
                    state: key(1),
                    value: rational(1),
                },
                ExactProbabilityValue {
                    state: key(2),
                    value: rational(0),
                },
            ],
        }
    }

    #[test]
    fn checker_reconstructs_action_level_zero_time_mec_best_exit() {
        let graph = zero_time_mec_graph();
        let minimum = check_exact_reachability(
            &graph,
            &zero_time_mec_certificate(0),
            ProbabilityObjective::Minimum,
            &Bound::AtLeast(rational(0)),
            GraphCycles::CollapseNonprogressive,
            &Cancel::new(),
        )
        .expect("checker evaluates the minimum MEC exit");
        assert!(matches!(
            minimum,
            ExactProbabilityCertificateCheck::Accepted(_)
        ));
        let maximum = check_exact_reachability(
            &graph,
            &zero_time_mec_certificate(1),
            ProbabilityObjective::Maximum,
            &Bound::AtLeast(rational(1)),
            GraphCycles::CollapseNonprogressive,
            &Cancel::new(),
        )
        .expect("checker evaluates the maximum MEC exit");
        assert!(matches!(
            maximum,
            ExactProbabilityCertificateCheck::Accepted(_)
        ));
        let forged = check_exact_reachability(
            &graph,
            &zero_time_mec_certificate(1),
            ProbabilityObjective::Minimum,
            &Bound::AtLeast(rational(0)),
            GraphCycles::CollapseNonprogressive,
            &Cancel::new(),
        )
        .expect("a non-optimal MEC value is a typed rejection");
        assert!(matches!(
            forged,
            ExactProbabilityCertificateCheck::Rejected(_)
        ));
    }

    #[test]
    fn checker_does_not_collapse_a_leaky_zero_time_cycle() {
        let initial = key(0);
        let target = key(1);
        let mut states = BTreeMap::new();
        states.insert(
            initial.clone(),
            CheckerState {
                terminal: None,
                choices: vec![vec![edge(0, 1, 2), edge(1, 1, 2)]],
            },
        );
        states.insert(
            target.clone(),
            CheckerState {
                terminal: Some(true),
                choices: Vec::new(),
            },
        );
        let graph = CheckerGraph {
            initial_states: vec![initial.clone()],
            initial,
            states,
            scheduler_actions: Default::default(),
            actions_by_state: None,
        };
        let certificate = ExactProbabilityCertificate {
            values: vec![
                ExactProbabilityValue {
                    state: key(0),
                    value: rational(1),
                },
                ExactProbabilityValue {
                    state: target,
                    value: rational(1),
                },
            ],
        };
        let checked = check_exact_reachability(
            &graph,
            &certificate,
            ProbabilityObjective::Minimum,
            &Bound::AtLeast(rational(1)),
            GraphCycles::CollapseNonprogressive,
            &Cancel::new(),
        )
        .expect("the leaky cycle has an exact checker value");
        assert!(matches!(
            checked,
            ExactProbabilityCertificateCheck::Accepted(_)
        ));
    }

    /// FR-920 "Keys" by hand: a digital key outside a tie decision state is
    /// FR-196's eight-member key with `pending` `null`, byte for byte; the
    /// tie decision state's `pending` alternative leaves it unchanged.
    #[trace("FR-196-AC-6")]
    #[test]
    fn a_digital_key_without_a_tie_keeps_its_bytes() {
        let key = digital_probability_product_key(DigitalProductKeyInput {
            binding: None,
            discrete: json!([]),
            unit: json!("second"),
            scale: 1,
            clocks: Vec::new(),
            deadline: Some(DigitalDeadlineKey {
                limit: 2,
                elapsed: 0,
            }),
            tail: DigitalTail::Running,
            monitor: Some(json!(["deadline", "eventually", "pending"]).into()),
            accumulator: None,
            pending: None,
            elapsed: None,
            window: None,
        })
        .expect("a valid digital key");
        assert_eq!(
            std::str::from_utf8(key.as_bytes()).expect("JCS text"),
            concat!(
                r#"["filament.probability-product-key/v1",null,null,null,"#,
                r#"["filament.simulation.state-key/v1",["digital",[],"second","1",[],"#,
                r#"["deadline","2","0"],"running"]],"#,
                r#"["deadline","eventually","pending"],null,null]"#
            )
        );
    }

    /// FR-920-AC-13: a time-window-measure key reads back to the members
    /// that write it byte for byte; the same key with FR-196's untimed
    /// measure key written around it, with noncanonical bytes, with its clocks
    /// out of identity order, or with an instance or activation, is not a
    /// digital key.
    #[trace("FR-196-AC-6", "FR-920-AC-13")]
    #[test]
    fn a_window_key_reads_back_to_the_members_that_write_it() {
        let input = DigitalProductKeyInput {
            binding: Some(json!({"over": null, "each": ["c"]})),
            discrete: json!([["phase", "1"]]),
            unit: json!(["declared", ["package", "model", "unit", 0]]),
            scale: 1,
            clocks: vec![
                DigitalClockKey {
                    identity: json!([["package", "model", "object_type", 1], "a", ["c"]]),
                    value: 0,
                    cap: 3,
                },
                DigitalClockKey {
                    identity: json!([["package", "model", "object_type", 1], "x", ["c"]]),
                    value: 2,
                    cap: 3,
                },
            ],
            deadline: None,
            tail: DigitalTail::IdleEntry,
            monitor: Some(json!(["measure", null, "censored"]).into()),
            accumulator: Some(json!(["steps", true, "1"])),
            pending: None,
            elapsed: None,
            window: Some((11, 12)),
        };
        let key = digital_probability_product_key(input.clone()).expect("a window key");
        assert_eq!(DigitalProductKeyInput::read(&key), Some(input));
        let flat: Value = serde_json::from_slice(key.as_bytes()).expect("JSON");
        let mut wrapped = flat.clone();
        wrapped[4] = json!(["filament.simulation.state-key/v1", flat.clone()]);
        wrapped[5] = json!(["measure", "0", "censored"]);
        wrapped[6] = json!(["steps", true, ["censored"]]);
        let wrapped = ProbabilityProductKey(canonical_json(&wrapped).expect("JCS"));
        assert!(DigitalProductKeyInput::read(&wrapped).is_none());
        let mut padded = String::from_utf8(key.as_bytes().to_vec()).expect("JCS text");
        padded.insert(1, ' ');
        let padded = ProbabilityProductKey(padded.into_bytes());
        assert!(DigitalProductKeyInput::read(&padded).is_none());
        let altered = |change: &dyn Fn(&mut Value)| {
            let mut altered = flat.clone();
            change(&mut altered);
            ProbabilityProductKey(canonical_json(&altered).expect("JCS"))
        };
        let reversed = altered(&|key| {
            key[4][1][4].as_array_mut().expect("clocks").reverse();
        });
        let instance = altered(&|key| key[2] = json!(["c"]));
        let activation = altered(&|key| key[3] = json!(["c"]));
        for other in [reversed, instance, activation] {
            assert!(DigitalProductKeyInput::read(&other).is_none());
        }
    }

    #[test]
    fn checker_mec_progress_uses_the_checked_deadline_clock() {
        let key = |elapsed| {
            digital_probability_product_key(DigitalProductKeyInput {
                binding: None,
                discrete: json!([]),
                unit: json!("second"),
                scale: 1,
                clocks: Vec::new(),
                deadline: Some(DigitalDeadlineKey { limit: 2, elapsed }),
                tail: DigitalTail::Running,
                monitor: Some(json!(["deadline", "eventually", "pending"]).into()),
                accumulator: None,
                pending: None,
                elapsed: None,
                window: None,
            })
            .expect("digital timed keys are valid")
        };
        assert!(timed_axes::edge_is_zero_time(&key(0), &key(0)));
        assert!(!timed_axes::edge_is_zero_time(&key(0), &key(1)));

        let no_clock = digital_probability_product_key(DigitalProductKeyInput {
            binding: None,
            discrete: json!([]),
            unit: json!("second"),
            scale: 1,
            clocks: Vec::new(),
            deadline: None,
            tail: DigitalTail::Running,
            monitor: None,
            accumulator: None,
            pending: None,
            elapsed: None,
            window: None,
        })
        .expect("clockless timed key is valid");
        let one_clock = digital_probability_product_key(DigitalProductKeyInput {
            binding: None,
            discrete: json!([]),
            unit: json!("second"),
            scale: 1,
            clocks: vec![DigitalClockKey {
                identity: json!(["Type", "clock", ["u", "object"]]),
                value: 0,
                cap: 2,
            }],
            deadline: None,
            tail: DigitalTail::Running,
            monitor: None,
            accumulator: None,
            pending: None,
            elapsed: None,
            window: None,
        })
        .expect("clocked timed key is valid");
        let graph = |state: ProbabilityProductKey| CheckerGraph {
            initial: state.clone(),
            initial_states: vec![state.clone()],
            actions_by_state: None,
            states: BTreeMap::from([(
                state.clone(),
                CheckerState {
                    terminal: None,
                    choices: vec![vec![ProbabilityEdge {
                        target: state,
                        probability: rational(1),
                    }]],
                },
            )]),
            scheduler_actions: Default::default(),
        };
        let positive_cost = BTreeMap::from([(no_clock.clone(), vec![vec![rational(1)]])]);
        assert!(nonprogressive_end_components(
            &graph(no_clock),
            &Cancel::new(),
            Some(&positive_cost),
            &mut GraphWork::default(),
        )
        .expect("clockless time progress is understood")
        .is_empty());
        let reset_cost = BTreeMap::from([(one_clock.clone(), vec![vec![rational(1)]])]);
        assert_eq!(
            nonprogressive_end_components(
                &graph(one_clock),
                &Cancel::new(),
                Some(&reset_cost),
                &mut GraphWork::default(),
            )
            .expect("a positive-cost reset loop remains nonprogressive")
            .len(),
            1
        );
    }

    fn certificate(initial_value: Rational) -> ExactProbabilityCertificate {
        ExactProbabilityCertificate {
            values: vec![
                ExactProbabilityValue {
                    state: key(0),
                    value: initial_value,
                },
                ExactProbabilityValue {
                    state: key(1),
                    value: rational(1),
                },
                ExactProbabilityValue {
                    state: key(2),
                    value: rational(0),
                },
            ],
        }
    }

    #[trace("TC-636")]
    #[test]
    fn the_claim_fixes_the_scheduler_objective() {
        let half = || Rational::new(Integer::from(1_i64), Integer::from(2_i64)).unwrap();
        let every = ProbScheduler::Every;
        let workload = ProbScheduler::Workload("W".to_owned());
        assert_eq!(
            claim_objective(&every, &Bound::AtLeast(half())),
            ProbabilityObjective::Minimum
        );
        assert_eq!(
            claim_objective(&every, &Bound::AtMost(half())),
            ProbabilityObjective::Maximum
        );
        for bound in [Bound::AtLeast(half()), Bound::AtMost(half())] {
            assert_eq!(
                claim_objective(&workload, &bound),
                ProbabilityObjective::Workload
            );
        }
    }

    #[trace("TC-636")]
    #[test]
    fn bounded_model_product_key_uses_the_complete_fr196_v1_tuple() {
        let model = include_bytes!(
            "../../tools/fsl-probability-check/tests/fixtures/link.model-key-0.json"
        );
        let key = product_key(None, model).expect("the production model key encodes");
        let actual: serde_json::Value =
            serde_json::from_slice(key.as_bytes()).expect("the key is JSON");
        assert_eq!(
            actual,
            serde_json::json!([
                "filament.probability-product-key/v1",
                null,
                null,
                null,
                [
                    "filament.simulation.state-key/v1",
                    serde_json::from_slice::<Value>(model).unwrap()
                ],
                null,
                null,
                null
            ])
        );
    }

    #[trace("TC-636")]
    #[test]
    fn exact_certificate_checks_each_state_and_reports_first_bad_key() {
        let graph = graph();
        let result = check_exact_reachability(
            &graph,
            &certificate(Rational::new(Integer::from(4_i64), Integer::from(5_i64)).unwrap()),
            ProbabilityObjective::Minimum,
            &Bound::AtLeast(Rational::new(Integer::from(3_i64), Integer::from(4_i64)).unwrap()),
            GraphCycles::Reject,
            &Cancel::new(),
        )
        .expect("the checker graph is acyclic and closed");
        assert_eq!(
            result,
            ExactProbabilityCertificateCheck::Accepted(ExactProbabilityAcceptance {
                initial_values: None,
                bound: None,
                policy: Vec::new(),
                document: None,
                value: Rational::new(Integer::from(4_i64), Integer::from(5_i64)).unwrap(),
                side: ProbabilityBoundSide::AtLeast,
                certificate: certificate(
                    Rational::new(Integer::from(4_i64), Integer::from(5_i64)).unwrap()
                ),
            })
        );

        let rejected_result = check_exact_reachability(
            &graph,
            &certificate(Rational::new(Integer::from(9_i64), Integer::from(10_i64)).unwrap()),
            ProbabilityObjective::Minimum,
            &Bound::AtLeast(Rational::new(Integer::from(3_i64), Integer::from(4_i64)).unwrap()),
            GraphCycles::Reject,
            &Cancel::new(),
        )
        .expect("the checker graph is acyclic and closed");
        assert_eq!(
            rejected_result,
            rejected(ProbabilityCertificateRule::InequalityFails, key(0))
        );
    }

    #[trace("TC-636")]
    #[test]
    fn exact_certificate_rejects_threshold_miss_and_cycles() {
        let graph = graph();
        let missed = check_exact_reachability(
            &graph,
            &certificate(Rational::new(Integer::from(4_i64), Integer::from(5_i64)).unwrap()),
            ProbabilityObjective::Minimum,
            &Bound::AtLeast(Rational::new(Integer::from(9_i64), Integer::from(10_i64)).unwrap()),
            GraphCycles::Reject,
            &Cancel::new(),
        )
        .expect("the checker graph is acyclic and closed");
        assert_eq!(
            missed,
            rejected(ProbabilityCertificateRule::ThresholdMissed, key(0))
        );

        let mut cyclic = graph;
        let state = cyclic.states.get_mut(&key(2)).unwrap();
        state.terminal = None;
        state.choices = vec![vec![edge(2, 1, 1)]];
        for objective in [
            ProbabilityObjective::Minimum,
            ProbabilityObjective::Maximum,
            ProbabilityObjective::Workload,
        ] {
            assert_eq!(
                check_exact_reachability(
                    &cyclic,
                    &certificate(
                        Rational::new(Integer::from(4_i64), Integer::from(5_i64)).unwrap()
                    ),
                    objective,
                    &Bound::AtLeast(rational(0)),
                    GraphCycles::Reject,
                    &Cancel::new(),
                ),
                Err(ExactProbabilityGraphError::Cycle)
            );
        }
    }

    #[trace("TC-636")]
    #[test]
    fn an_untimed_wait_loop_cannot_certify_a_scheduler_minimum() {
        // `wait` loops on the start state, `flip` reaches the target: a
        // scheduler that waits forever never reaches it, so the value 1 is
        // forged under either optimization.
        let initial = key(0);
        let target = key(1);
        let mut states = BTreeMap::new();
        states.insert(
            initial.clone(),
            CheckerState {
                terminal: None,
                choices: vec![vec![edge(0, 1, 1)], vec![edge(1, 1, 1)]],
            },
        );
        states.insert(
            target,
            CheckerState {
                terminal: Some(true),
                choices: Vec::new(),
            },
        );
        let graph = CheckerGraph {
            initial_states: vec![initial.clone()],
            initial,
            states,
            scheduler_actions: Default::default(),
            actions_by_state: None,
        };
        let forged = ExactProbabilityCertificate {
            values: vec![
                ExactProbabilityValue {
                    state: key(0),
                    value: rational(1),
                },
                ExactProbabilityValue {
                    state: key(1),
                    value: rational(1),
                },
            ],
        };
        for objective in [ProbabilityObjective::Minimum, ProbabilityObjective::Maximum] {
            assert_eq!(
                check_exact_reachability(
                    &graph,
                    &forged,
                    objective,
                    &Bound::AtLeast(
                        Rational::new(Integer::from(9_i64), Integer::from(10_i64)).unwrap()
                    ),
                    GraphCycles::Reject,
                    &Cancel::new(),
                ),
                Err(ExactProbabilityGraphError::Cycle)
            );
        }
    }

    #[trace("TC-636")]
    #[test]
    fn cancellation_stops_every_observed_graph_validation_poll() {
        use std::sync::atomic::{AtomicU32, Ordering};
        use std::sync::{Arc, OnceLock};

        let graph = graph();
        let certificate =
            certificate(Rational::new(Integer::from(4_i64), Integer::from(5_i64)).unwrap());
        let bound = Bound::AtLeast(rational(0));
        let run = |cancel: &Cancel| {
            check_exact_reachability(
                &graph,
                &certificate,
                ProbabilityObjective::Minimum,
                &bound,
                GraphCycles::Reject,
                cancel,
            )
        };
        let live = Cancel::new();
        let _counting = live.count_charges();
        assert!(matches!(
            run(&live),
            Ok(ExactProbabilityCertificateCheck::Accepted(_))
        ));
        let total = live.charges();
        assert!(total > 0);
        for cause in [CancelCause::Requested, CancelCause::Deadline] {
            for at in 1..=total {
                let slot = Arc::new(OnceLock::<Cancel>::new());
                let weak = Arc::downgrade(&slot);
                let seen = Arc::new(AtomicU32::new(0));
                let count = Arc::clone(&seen);
                let cancel = Cancel::observing(move || {
                    if count.fetch_add(1, Ordering::Relaxed) + 1 == at {
                        weak.upgrade()
                            .expect("the run owns the slot")
                            .get()
                            .expect("the slot is initialized")
                            .cancel(cause);
                    }
                });
                slot.set(cancel.clone())
                    .expect("the slot is initialized once");
                assert_eq!(
                    run(&cancel),
                    Err(ExactProbabilityGraphError::Cancelled(cause)),
                    "validation poll {at}/{total} must stop instead of accepting"
                );
                assert_eq!(seen.load(Ordering::Relaxed), at);
            }
        }
    }

    #[trace("FR-196-AC-6")]
    #[test]
    fn digital_product_key_encodes_the_complete_timed_model_and_orders_clocks() {
        let key = digital_probability_product_key(DigitalProductKeyInput {
            binding: None,
            discrete: json!(["state", {"z": 1, "a": true}]),
            unit: json!(["unit", "second"]),
            scale: 10,
            clocks: vec![
                DigitalClockKey {
                    identity: json!(["Type", "zeta", ["u", "object-z"]]),
                    value: 1,
                    cap: 3,
                },
                DigitalClockKey {
                    identity: json!(["Type", "alpha", ["u", "object-a"]]),
                    value: 0,
                    cap: 3,
                },
            ],
            deadline: Some(DigitalDeadlineKey {
                limit: 4,
                elapsed: 1,
            }),
            tail: DigitalTail::IdleDelayed,
            monitor: None,
            accumulator: None,
            pending: None,
            elapsed: None,
            window: None,
        })
        .expect("the complete timed key is representable");
        assert_eq!(
            key.as_bytes(),
            br#"["filament.probability-product-key/v1",null,null,null,["filament.simulation.state-key/v1",["digital",["state",{"a":true,"z":1}],["unit","second"],"10",[[["Type","alpha",["u","object-a"]],"0","3"],[["Type","zeta",["u","object-z"]],"1","3"]],["deadline","4","1"],"idle-delayed"]],null,null,null]"#
        );
    }

    #[trace("FR-920-AC-1")]
    #[test]
    fn digital_elapsed_key_encodes_the_measure_clock_and_rejects_a_second_clock() {
        let key = |deadline, elapsed| {
            digital_probability_product_key(DigitalProductKeyInput {
                binding: None,
                discrete: json!([]),
                unit: json!(["unit", "second"]),
                scale: 1,
                clocks: Vec::new(),
                deadline,
                tail: DigitalTail::Running,
                monitor: Some(json!(["measure", null, "inactive"]).into()),
                accumulator: None,
                pending: None,
                elapsed,
                window: None,
            })
        };
        let inactive = key(None, Some((4, None))).expect("an inactive measure encodes");
        let active = key(None, Some((4, Some(0)))).expect("an active measure encodes");
        assert_ne!(inactive, active, "null differs from zero");
        assert!(String::from_utf8_lossy(inactive.as_bytes()).contains(r#"["elapsed","4",null]"#));
        assert!(
            key(None, Some((4, Some(5)))).is_ok(),
            "the clock is capped at W + 1"
        );
        assert_eq!(
            key(None, Some((4, Some(6)))),
            Err(ExactProbabilityGraphError::InvalidDigitalKey)
        );
        assert_eq!(
            key(
                Some(DigitalDeadlineKey {
                    limit: 4,
                    elapsed: 0
                }),
                Some((4, None))
            ),
            Err(ExactProbabilityGraphError::InvalidDigitalKey)
        );
    }

    /// A time-window measure's key carries `["window", H, w]` in the deadline
    /// slot, `w` at most `H + 1`, and no second claim clock.
    #[trace("FSpec-FR-725-AC-4")]
    #[test]
    fn digital_window_key_encodes_the_window_clock_and_rejects_a_second_clock() {
        let key = |deadline, elapsed, window| {
            digital_probability_product_key(DigitalProductKeyInput {
                binding: None,
                discrete: json!([]),
                unit: json!(["unit", "second"]),
                scale: 1,
                clocks: Vec::new(),
                deadline,
                tail: DigitalTail::Running,
                monitor: Some(json!(["fraction", null, "collecting"]).into()),
                accumulator: None,
                pending: None,
                elapsed,
                window,
            })
        };
        let capped = key(None, None, Some((5, 6))).expect("the clock is capped at H + 1");
        assert!(String::from_utf8_lossy(capped.as_bytes()).contains(r#"["window","5","6"]"#));
        assert_ne!(
            key(None, None, Some((5, 5))).expect("an open window encodes"),
            capped
        );
        assert_eq!(
            key(None, None, Some((5, 7))),
            Err(ExactProbabilityGraphError::InvalidDigitalKey)
        );
        assert_eq!(
            key(
                Some(DigitalDeadlineKey {
                    limit: 5,
                    elapsed: 0
                }),
                None,
                Some((5, 0))
            ),
            Err(ExactProbabilityGraphError::InvalidDigitalKey)
        );
        assert_eq!(
            key(None, Some((5, None)), Some((5, 0))),
            Err(ExactProbabilityGraphError::InvalidDigitalKey)
        );
    }

    #[test]
    fn strict_upper_terminal_rewards_at_zero_follow_tight_actions() {
        let ratio = |numerator: i64, denominator: i64| {
            Rational::new(Integer::from(numerator), Integer::from(denominator))
                .expect("nonzero denominator")
        };
        let terminal = || CheckerState {
            terminal: Some(true),
            choices: Vec::new(),
        };
        // s0 = key(0); the tight choice reaches t1 = key(1) with 9/10 and
        // t2 = key(2) with 1/10, so its value is 9/100 - 9/100 = 0; the
        // optional second choice reaches sx = key(3) with value -1/2.
        let graph = |with_other: bool| {
            let mut choices = vec![vec![edge(1, 9, 10), edge(2, 1, 10)]];
            if with_other {
                choices.push(vec![edge(3, 1, 1)]);
            }
            let mut states = BTreeMap::new();
            states.insert(
                key(0),
                CheckerState {
                    terminal: None,
                    choices,
                },
            );
            for target in 1..=3 {
                states.insert(key(target), terminal());
            }
            CheckerGraph {
                initial: key(0),
                initial_states: vec![key(0)],
                states,
                scheduler_actions: Default::default(),
                actions_by_state: None,
            }
        };
        let rewards: BTreeMap<_, _> = BTreeMap::from([
            (key(1), ratio(1, 10)),
            (key(2), ratio(-9, 10)),
            (key(3), ratio(-1, 2)),
        ]);
        let certificate = |initial: Rational| ExactProbabilityCertificate {
            values: vec![
                ExactProbabilityValue {
                    state: key(0),
                    value: initial,
                },
                ExactProbabilityValue {
                    state: key(1),
                    value: ratio(1, 10),
                },
                ExactProbabilityValue {
                    state: key(2),
                    value: ratio(-9, 10),
                },
                ExactProbabilityValue {
                    state: key(3),
                    value: ratio(-1, 2),
                },
            ],
        };
        let check = |graph: &CheckerGraph, initial: Rational, activated: &[u8]| {
            check_exact_terminal_rewards(
                graph,
                &rewards,
                &certificate(initial),
                ProbabilityObjective::Maximum,
                &Bound::AtMost(rational(0)),
                RewardValues::StrictUpper,
                ProbabilityBoundSide::AtLeast,
                &activated.iter().copied().map(key).collect(),
                TerminalOrder::Topological,
                &Cancel::new(),
                &mut GraphWork::default(),
            )
            .expect("the check settles")
        };
        // (a) The initial state is activated: the tight search rejects there.
        match check(&graph(false), rational(0), &[0]) {
            ExactProbabilityCertificateCheck::Rejected(rejection) => {
                assert_eq!(rejection.rule, ProbabilityCertificateRule::InequalityFails);
                assert_eq!(
                    rejection.at,
                    ProbabilityCertificateLocus::ProductState(key(0))
                );
            }
            other => panic!("expected a rejection, got {other:?}"),
        }
        // (b) Only a non-tight choice reaches the activated state: accepted
        // with the claim's side.
        match check(&graph(true), rational(0), &[3]) {
            ExactProbabilityCertificateCheck::Accepted(accepted) => {
                assert_eq!(accepted.side, ProbabilityBoundSide::AtLeast);
                assert_eq!(accepted.value, rational(0));
            }
            other => panic!("expected an acceptance, got {other:?}"),
        }
        // (c) An initial value below the best choice is unsound.
        match check(&graph(false), ratio(-1, 20), &[]) {
            ExactProbabilityCertificateCheck::Rejected(rejection) => {
                assert_eq!(rejection.rule, ProbabilityCertificateRule::InequalityFails);
            }
            other => panic!("expected a rejection, got {other:?}"),
        }
    }

    /// FR-203-AC-24: the independent checker combines expected-reward values
    /// across every initial root using the claim's adverse direction.
    #[trace("FR-203-AC-24")]
    #[test]
    fn exact_terminal_reward_checks_every_initial_root() {
        let ratio = |numerator: i64, denominator: i64| {
            Rational::new(Integer::from(numerator), Integer::from(denominator))
                .expect("nonzero denominator")
        };
        let roots = [key(0), key(1)];
        let graph = CheckerGraph {
            initial: roots[0].clone(),
            initial_states: roots.to_vec(),
            states: BTreeMap::from([
                (
                    roots[0].clone(),
                    CheckerState {
                        terminal: Some(true),
                        choices: Vec::new(),
                    },
                ),
                (
                    roots[1].clone(),
                    CheckerState {
                        terminal: Some(true),
                        choices: Vec::new(),
                    },
                ),
            ]),
            scheduler_actions: Default::default(),
            actions_by_state: None,
        };
        let rewards = BTreeMap::from([
            (roots[0].clone(), ratio(1, 1)),
            (roots[1].clone(), ratio(0, 1)),
        ]);
        let certificate = ExactProbabilityCertificate {
            values: vec![
                ExactProbabilityValue {
                    state: roots[0].clone(),
                    value: ratio(1, 1),
                },
                ExactProbabilityValue {
                    state: roots[1].clone(),
                    value: ratio(0, 1),
                },
            ],
        };
        let check = |bound, objective| {
            check_exact_terminal_rewards(
                &graph,
                &rewards,
                &certificate,
                objective,
                &bound,
                RewardValues::Exact,
                ProbabilityBoundSide::AtLeast,
                &BTreeSet::new(),
                TerminalOrder::Topological,
                &Cancel::new(),
                &mut GraphWork::default(),
            )
            .expect("the check settles")
        };
        match check(Bound::AtLeast(ratio(1, 2)), ProbabilityObjective::Minimum) {
            ExactProbabilityCertificateCheck::Rejected(rejection) => {
                assert_eq!(rejection.rule, ProbabilityCertificateRule::ThresholdMissed);
                assert_eq!(
                    rejection.at,
                    ProbabilityCertificateLocus::ProductState(roots[1].clone())
                );
            }
            other => panic!("expected the lower bound to fail at the adverse root, got {other:?}"),
        }
        match check(Bound::AtMost(ratio(1, 1)), ProbabilityObjective::Maximum) {
            ExactProbabilityCertificateCheck::Accepted(accepted) => {
                assert_eq!(accepted.value, ratio(1, 1));
            }
            other => panic!("expected the upper bound to pass across both roots, got {other:?}"),
        }
    }

    #[trace("FR-196-AC-6")]
    #[test]
    fn digital_product_key_rejects_invalid_scale_clock_and_deadline_values() {
        let clock = || DigitalClockKey {
            identity: json!(["Type", "clock", ["u", "object"]]),
            value: 1,
            cap: 1,
        };
        let key = |scale, clocks, deadline| {
            digital_probability_product_key(DigitalProductKeyInput {
                binding: None,
                discrete: json!([]),
                unit: json!(["unit", "second"]),
                scale,
                clocks,
                deadline,
                tail: DigitalTail::Running,
                monitor: None,
                accumulator: None,
                pending: None,
                elapsed: None,
                window: None,
            })
        };
        assert_eq!(
            key(0, vec![], None),
            Err(ExactProbabilityGraphError::InvalidDigitalKey)
        );
        assert_eq!(
            key(
                1,
                vec![DigitalClockKey {
                    value: 2,
                    ..clock()
                }],
                None
            ),
            Err(ExactProbabilityGraphError::InvalidDigitalKey)
        );
        assert_eq!(
            key(1, vec![clock(), clock()], None),
            Err(ExactProbabilityGraphError::InvalidDigitalKey)
        );
        assert_eq!(
            key(
                1,
                vec![clock()],
                Some(DigitalDeadlineKey {
                    limit: 1,
                    elapsed: 3,
                })
            ),
            Err(ExactProbabilityGraphError::InvalidDigitalKey)
        );
    }

    /// A hand-built graph over the states `0..` with the given choices; a
    /// state with no choice listed is terminal (`1` accepts, others reject).
    fn hand_graph(choices: &[(u8, Vec<Vec<ProbabilityEdge>>)], terminals: &[u8]) -> CheckerGraph {
        let mut states = BTreeMap::new();
        for (state, state_choices) in choices {
            states.insert(
                key(*state),
                CheckerState {
                    terminal: None,
                    choices: state_choices.clone(),
                },
            );
        }
        for state in terminals {
            states.insert(
                key(*state),
                CheckerState {
                    terminal: Some(*state == 1),
                    choices: Vec::new(),
                },
            );
        }
        CheckerGraph {
            initial: key(0),
            initial_states: vec![key(0)],
            states,
            scheduler_actions: Default::default(),
            actions_by_state: None,
        }
    }

    /// FR-921 item 5 by hand: `0 -> 1` with probability 1 reaches the
    /// terminal `1` under every choice; a leaky self-loop `0 -> {0: 1/2,
    /// 1: 1/2}` reaches it with probability `sum (1/2)^k = 1` too.
    #[trace("TC-2490", "FR-921-AC-14")]
    #[test]
    fn a_chain_and_a_leaky_loop_stop_for_every_scheduler() {
        let chain = hand_graph(&[(0, vec![vec![edge(1, 1, 1)]])], &[1]);
        assert_eq!(
            stops_for_every_scheduler(&chain, &[], &Cancel::new(), &mut GraphWork::default()),
            Ok(None)
        );
        let leaky = hand_graph(&[(0, vec![vec![edge(0, 1, 2), edge(1, 1, 2)]])], &[1]);
        assert_eq!(
            stops_for_every_scheduler(&leaky, &[], &Cancel::new(), &mut GraphWork::default()),
            Ok(None)
        );
    }

    /// FR-921-AC-10 by hand: state 0 offers `0 -> 1` and a self-loop that
    /// takes time (no component holds it). A scheduler that always loops
    /// never stops, so 0 lies outside `F` and the check names it; its only
    /// choice being the loop names it too.
    #[trace("TC-2490", "FR-921-AC-14")]
    #[test]
    fn a_positive_time_self_loop_does_not_stop() {
        let choosing = hand_graph(&[(0, vec![vec![edge(1, 1, 1)], vec![edge(0, 1, 1)]])], &[1]);
        assert_eq!(
            stops_for_every_scheduler(&choosing, &[], &Cancel::new(), &mut GraphWork::default()),
            Ok(Some(key(0)))
        );
        let only = hand_graph(
            &[
                (0, vec![vec![edge(0, 1, 1)]]),
                (3, vec![vec![edge(1, 1, 1)]]),
            ],
            &[1],
        );
        assert_eq!(
            stops_for_every_scheduler(&only, &[], &Cancel::new(), &mut GraphWork::default()),
            Ok(Some(key(0)))
        );
    }

    /// FR-921-AC-10 by hand: the zero-time component `{0, 2}` (`0 -> 2`,
    /// `2 -> 0`, and the exit `2 -> {0: 1/2, 1: 1/2}`) stops once taken as
    /// one state whose one choice is that exit, which reaches the terminal
    /// `1` with positive probability; on the raw graph the internal choices
    /// leave 0 and 2 outside `F`. A component whose members have no exit
    /// stays outside `F`.
    #[trace("TC-2490", "FR-921-AC-14")]
    #[test]
    fn a_zero_time_component_with_an_exit_stops_only_collapsed() {
        let graph = hand_graph(
            &[
                (0, vec![vec![edge(2, 1, 1)]]),
                (
                    2,
                    vec![vec![edge(0, 1, 1)], vec![edge(0, 1, 2), edge(1, 1, 2)]],
                ),
            ],
            &[1],
        );
        let component = vec![vec![key(0), key(2)]];
        assert_eq!(
            stops_for_every_scheduler(
                &graph,
                &component,
                &Cancel::new(),
                &mut GraphWork::default()
            ),
            Ok(None)
        );
        assert_eq!(
            stops_for_every_scheduler(&graph, &[], &Cancel::new(), &mut GraphWork::default()),
            Ok(Some(key(0)))
        );
        let closed = hand_graph(
            &[
                (0, vec![vec![edge(2, 1, 1)]]),
                (2, vec![vec![edge(0, 1, 1)]]),
            ],
            &[1],
        );
        assert_eq!(
            stops_for_every_scheduler(
                &closed,
                &component,
                &Cancel::new(),
                &mut GraphWork::default()
            ),
            Ok(Some(key(0)))
        );
    }

    /// FR-921-AC-23: with a work budget of 0 units each graph pass stops at
    /// the first edge it reads, with the meter's own work-unit refusal.
    #[trace("TC-2490", "FR-921-AC-23")]
    #[test]
    fn a_spent_work_budget_stops_each_graph_pass() {
        let graph = hand_graph(&[(0, vec![vec![edge(0, 1, 2), edge(1, 1, 2)]])], &[1]);
        let values: BTreeMap<_, _> = [(key(0), rational(1)), (key(1), rational(1))]
            .into_iter()
            .collect();
        let stopped = |pass: &dyn Fn(&mut GraphWork<'_>) -> Option<ExactProbabilityGraphError>| {
            let mut limits = crate::AccountingLimits::default().0;
            limits.work_units = 0;
            let mut meter = filament_exact::Meter::new(limits);
            let mut work = GraphWork::metered(&mut meter);
            assert_eq!(
                pass(&mut work),
                Some(ExactProbabilityGraphError::LimitReached)
            );
            let spent = work.spent.expect("the meter refused");
            assert_eq!(spent.limit_kind, filament_exact::LimitKind::WorkUnits);
        };
        stopped(&|work| nonprogressive_end_components(&graph, &Cancel::new(), None, work).err());
        stopped(&|work| stops_for_every_scheduler(&graph, &[], &Cancel::new(), work).err());
        stopped(&|work| {
            component_exit_value(
                &graph,
                &[key(0)],
                &values,
                ProbabilityObjective::Maximum,
                &Cancel::new(),
                work,
            )
            .err()
        });
    }

    /// FR-204 "Zero-delay cycles" by hand: the component `{0}` with the
    /// internal loop `0 -> 0`, the exits `0 -> 1` (value 1) and `0 -> 2`
    /// (value 0), and the leaky exit `0 -> {0: 1/2, 1: 1/2}`, whose exit
    /// value is `(1/2 * 1) / (1 - 1/2) = 1`. The best exit is 1 for the
    /// maximum and 0 for the minimum; a choice of mass `1/2` is rejected at
    /// its member.
    #[trace("TC-2490", "FR-921-AC-15")]
    #[test]
    fn a_component_is_valued_at_its_best_exit() {
        let graph = hand_graph(
            &[(
                0,
                vec![
                    vec![edge(0, 1, 1)],
                    vec![edge(1, 1, 1)],
                    vec![edge(2, 1, 1)],
                    vec![edge(0, 1, 2), edge(1, 1, 2)],
                ],
            )],
            &[1, 2],
        );
        let values: BTreeMap<_, _> = [
            (key(0), rational(0)),
            (key(1), rational(1)),
            (key(2), rational(0)),
        ]
        .into_iter()
        .collect();
        let members = [key(0)];
        assert_eq!(
            component_exit_value(
                &graph,
                &members,
                &values,
                ProbabilityObjective::Maximum,
                &Cancel::new(),
                &mut GraphWork::default()
            ),
            Ok(Ok(rational(1)))
        );
        assert_eq!(
            component_exit_value(
                &graph,
                &members,
                &values,
                ProbabilityObjective::Minimum,
                &Cancel::new(),
                &mut GraphWork::default()
            ),
            Ok(Ok(rational(0)))
        );
        let short = hand_graph(&[(0, vec![vec![edge(1, 1, 2)]])], &[1]);
        assert_eq!(
            component_exit_value(
                &short,
                &members,
                &values,
                ProbabilityObjective::Maximum,
                &Cancel::new(),
                &mut GraphWork::default()
            ),
            Ok(Err(key(0)))
        );
    }
}
