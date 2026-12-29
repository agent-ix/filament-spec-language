// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-201's closed probability document profiles and strict JCS codec.

pub(crate) use crate::limits::model_check_limits::ProbabilityDocumentIoLimits;
use base64::engine::general_purpose::URL_SAFE_NO_PAD;
use base64::Engine;
use ix_trace_rs::implements;
use serde::{Deserialize, Serialize};

use super::*;

#[cfg(test)]
pub(super) fn rational(value: i64) -> Rational {
    fsl_replay_base::test_support::fixture_rational(value, 1)
}

#[cfg(feature = "test-support")]
thread_local! {
    static PRODUCT_KEY_MEMBERSHIP_CHECKS: std::cell::Cell<usize> = const { std::cell::Cell::new(0) };
    static EXACT_ROWS: std::cell::Cell<ExactRowCounts> = std::cell::Cell::new(ExactRowCounts::default());
}

/// Test-only work completed in the actual document reader and checker.
#[cfg(feature = "test-support")]
#[derive(Clone, Copy, Debug, Default)]
pub struct ExactRowCounts {
    /// Exact checks receiving typed rows alongside the bytes.
    pub checks: usize,
    /// Successfully verified source-backed single-choice equations.
    pub verified: usize,
    /// Nonterminal rows checked with ordinary arithmetic.
    pub ordinary: usize,
    /// Single choices routed to ordered arithmetic before verification.
    pub ordered_fallbacks: usize,
    /// Canonical pairs reused in the writer's self-read.
    pub written: usize,
    /// Canonical pairs reused during independent checking.
    pub checked: usize,
    /// Supplied rows whose key or rational did not match the wire.
    pub misses: usize,
}

#[cfg(feature = "test-support")]
impl ExactRowCounts {
    /// Read and clear this thread's counters.
    pub fn take() -> Self {
        EXACT_ROWS.take()
    }

    fn observe(update: impl FnOnce(&mut Self)) {
        let mut counts = EXACT_ROWS.get();
        update(&mut counts);
        EXACT_ROWS.set(counts);
    }
}

#[derive(Clone, Copy)]
enum RowHints<'a> {
    None,
    Writer(&'a [ExactProbabilityValue]),
    Checker(&'a [ExactProbabilityValue]),
}

/// Test-only access to the product-key membership count on the current thread.
#[cfg(feature = "test-support")]
pub struct ProductKeyMembershipProbe;

#[cfg(feature = "test-support")]
impl ProductKeyMembershipProbe {
    /// Reset this thread's count before exercising the actual checker entry.
    pub fn reset() {
        PRODUCT_KEY_MEMBERSHIP_CHECKS.with(|count| count.set(0));
    }

    /// Return this thread's count of checks performed by the actual checker.
    pub fn checks() -> usize {
        PRODUCT_KEY_MEMBERSHIP_CHECKS.with(std::cell::Cell::get)
    }
}

#[cfg(feature = "test-support")]
pub(super) fn observe_product_key_membership_check() {
    PRODUCT_KEY_MEMBERSHIP_CHECKS.with(|count| count.set(count.get() + 1));
}

#[cfg(not(feature = "test-support"))]
pub(super) fn observe_product_key_membership_check() {}

pub(super) mod measure;
pub use measure::{
    assemble_measure_probability_document, conditional_measure_probability_certificate,
    read_measure_probability_certificate, write_measure_probability_certificate, MeasureObjective,
    MeasurePayoffKind, MeasureProbabilityDocument,
};
mod activation;
pub(super) use activation::read_general_activation_with_budget;
pub use activation::{
    read_general_activation_probability_certificate,
    write_general_activation_probability_certificate,
};
mod fair_elapsed;
mod fairness;
pub(super) mod instances;
#[cfg(feature = "test-support")]
pub use fairness::BoundedFairProbabilityPhase;
pub use fairness::Record as FairnessRecord;
pub(in crate::probability_certificate) use instances::{
    on_each_outcome, on_each_outcome_with_work_scope,
    replay_on_each_undefined_witness_with_work_scope,
};
pub use instances::{
    write_on_each_window_document, OnEachWindowActivation, OnEachWindowDocument, OnEachWindowReset,
    OnEachWindowResetPolicy, OnEachWindowRoot,
};
pub use instances::{OnEachInstances, OnEachOutcome};
pub(super) mod general_long_run;
pub mod key;
pub use general_long_run::{
    read_general_long_run_probability_certificate,
    read_general_long_run_reset_probability_certificate,
    write_general_long_run_probability_certificate,
    write_general_long_run_reset_probability_certificate, GeneralLongRunControl,
    GeneralLongRunDocument, NativeGeneralLongRunControl, ProbabilityLimitReading,
};
pub use key::digital_probability_product_key_with_delay;
pub(super) use key::{same_model_state_key, same_product_key};
mod mdp;
mod scheduler_choice;
pub use self::scheduler_choice::write_scheduler_choice;
pub(super) use mdp::read_probability_proof_document_in_scope;
#[cfg(feature = "test-support")]
pub use mdp::CyclicMdpProbabilityPhase;
pub use mdp::{
    assemble_probability_proof_document, read_probability_proof_document,
    write_probability_proof_document, write_probability_proof_document_with_work_scope,
    ProbabilityProofDocument, ProofProfile,
};
#[cfg(feature = "test-support")]
pub(crate) use mdp::{
    check_cyclic_mdp_probability_certificate_observing,
    check_cyclic_mdp_probability_certificate_with_identity,
};
use scheduler_choice::read_scheduler_choice;
pub(super) mod long_run;
pub(super) mod reset_long_run;
pub use reset_long_run::{
    read_reset_long_run_probability_certificate, write_reset_long_run_probability_certificate,
    ResetLongRunAnchor, ResetLongRunControl, ResetLongRunDocument, ResetLongRunInterval,
    ResetLongRunProjection, ResetLongRunRealization, ResetLongRunScope, ResetLongRunSide,
};
mod partial;
pub(super) mod refutation;
pub(crate) use crate::proof_result::claim_forms::SubsystemBoundKind;
#[cfg(feature = "test-support")]
pub use long_run::LongRunProbabilityPhase;
#[cfg(feature = "test-support")]
pub(crate) use long_run::{
    check_long_run_probability_certificate_observing,
    check_long_run_probability_certificate_with_identity,
};
pub use long_run::{
    read_long_run_probability_certificate, read_weighted_long_run_probability_certificate,
    write_long_run_probability_certificate, write_weighted_long_run_probability_certificate,
    LongRunClassPair, LongRunOptimization, LongRunPolicyChoice, LongRunPolicyRow,
    LongRunProbabilityComponent, LongRunProbabilityDocument, WeightedLongRunProbabilityDocument,
};
mod timed;
pub(crate) use timed::digital_key_clocks;
#[cfg(feature = "test-support")]
pub(crate) use timed::timed_certificate_route;
pub(in crate::probability_certificate) use timed::{
    activation_members, first_free_undefined_race, timed_prefix_without_operation,
};
pub use timed::{is_digital_timed_key, timed_certificate_model_state};
pub(super) use timed::{
    is_elapsed_quantile_claim, is_timed_witness_claim, is_window_claim, replay_elapsed_subsystem,
    replay_mean_subsystem, replay_timed_witness, replay_window_subsystem, replay_window_undefined,
};
pub mod stationary;
mod unit;
mod value_bounds;

pub use self::vocabulary::{
    ProbabilityDocumentError, ProbabilityDocumentLimit, ProbabilityDocumentLimits,
    ProbabilityDocumentPathSegment, ProbabilityDocumentWireLocus, TimedProbabilityForm,
    TimedProbabilityObjective, TimedProbabilityRoute, WorkloadFreeDelayRefusal,
};
pub(crate) use fsl_replay_base::probability_certificate::document::vocabulary;
pub use value_bounds::{
    read_value_bounds_measure_certificate, read_value_bounds_probability_certificate,
    read_value_bounds_probability_proof_document, write_value_bounds_certificate,
    write_value_bounds_measure_certificate, write_value_bounds_proof_document, BoundMembers,
    ValueBoundsMeasureCertificate, ValueBoundsPolicyHint, ValueBoundsProbabilityCertificate,
    ValueBoundsProbabilityProofDocument,
};
mod writer;

/// Write exact signed values for an elapsed quotient recipe in counterexample role.
#[implements("FR-877-AC-14", "FR-877-AC-18")]
pub fn write_elapsed_quantile_subsystem(
    document: &ProbabilityCertificateDocument,
    limits: ProbabilityDocumentLimits,
    cancel: &Cancel,
) -> Result<Vec<u8>, ProbabilityDocumentError> {
    writer::write_elapsed_quantile_subsystem(document, limits, cancel)
}
pub(crate) use crate::product_action::key_scope::ModelKeyScope;
pub(super) use key::admit_general_node_with_scope;
pub(super) use key::{
    activated_product_key, activated_product_key_with_budget, formula_product_key_with_budget,
    model_product_key, model_product_key_with_budget, reset_product_key_with_budget,
};

const PROFILE: &str = "filament.probability-objective/reachability/v1";
const STATE_PROFILE: &str = "filament.probability-objective/state-predicate/v1";
const REWARD_PROFILE: &str = "filament.probability-objective/expected-reward/v1";
const CYCLIC_REWARD_PROFILE: &str = "filament.probability-objective/dtmc-expected-reward/v1";
const CYCLIC_PROFILE: &str = "filament.probability-objective/cyclic-dtmc-eventual/v1";
const CYCLIC_MDP_PROFILE: &str = "filament.probability-objective/cyclic-mdp-eventual/v1";
const CYCLIC_STATE_PROFILE: &str = "filament.probability-objective/cyclic-dtmc-state-predicate/v1";
const CYCLIC_MDP_STATE_PROFILE: &str =
    "filament.probability-objective/cyclic-mdp-state-predicate/v1";
const CYCLIC_MDP_REWARD_PROFILE: &str =
    "filament.probability-objective/cyclic-mdp-expected-reward/v1";
const BOUNDED_FAIR_PROFILE: &str = "filament.probability-objective/bounded-fair-eventual/v1";
const FAIR_MDP_PROFILE: &str = "filament.probability-objective/cyclic-mdp-fair-eventual/v1";
const TIMED_PROFILE: &str = "filament.probability-objective/timed-product/v1";
const MAX_COUNT: u64 = 9_007_199_254_740_991;

/// Direct infinite-trace event represented by state-predicate evidence.
#[derive(Clone, Copy, Debug, Eq, PartialEq, Serialize, Deserialize)]
#[serde(rename_all = "lowercase")]
pub enum ProbabilityStateEvent {
    /// A holds until B, with B taking precedence.
    Until,
    /// P holds forever, including terminal stutter.
    Always,
}

/// Exact probability or expected-reward evidence, before semantic checking.
#[derive(Debug, Eq, PartialEq)]
pub struct ProbabilityCertificateDocument {
    /// Select the closed cyclic DTMC profile: eventual probability, or first-hit
    /// expected reward when `reward` is present. False preserves legacy selection.
    pub cyclic_dtmc: bool,
    /// Structural claim identity.
    pub identity: ObligationIdentity,
    /// Complete, strictly ordered reachable target keys.
    pub targets: Vec<ProbabilityProductKey>,
    /// Direct state-predicate event; absent for reachability/v1.
    pub event: Option<ProbabilityStateEvent>,
    /// Absorbing failures for a direct state-predicate event.
    pub failures: Vec<ProbabilityProductKey>,
    /// Named reward and normalized comparison unit; absent for probabilities.
    pub reward: Option<ProbabilityRewardObjective>,
    /// Operator selected by the checked claim.
    pub optimization: ProbabilityObjective,
    /// FR-920's timed-product route, unit, scale and form when this is a timed
    /// certificate.
    pub timed: Option<TimedProbabilityObjective>,
    /// Exact values, covering every reachable product state.
    pub values: Vec<ExactProbabilityValue>,
    /// Progress ranks for every reachable state. Cyclic reward requires progress
    /// for every non-target state, including states whose reward value is zero.
    pub ranking: Vec<(ProbabilityProductKey, u64)>,
    /// Optional fair-MDP or value-bounds action hints, as canonical choice bytes.
    pub policy: Option<Vec<(ProbabilityProductKey, Vec<u8>)>>,
}

/// FR-196's actual model-scoped reward identity and checked comparison unit.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct ProbabilityRewardObjective {
    /// Declaring model's structural node key.
    pub model: filament_exact::NodeKey,
    /// Checked reward identifier.
    pub name: filament_exact::Identifier,
    /// None for integer rewards; the admitted UnitId for quantities.
    pub unit: Option<filament_exact::UnitId>,
}

#[derive(Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
struct WireIdentity<N = Box<serde_json::value::RawValue>, M = String, O = u32> {
    node_id: N,
    model: Option<M>,
    ordinal: O,
}
#[derive(Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
struct WireObjective {
    profile: String,
    targets: Vec<String>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    event: Option<ProbabilityStateEvent>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    failures: Option<Vec<String>>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    reward: Option<(Box<serde_json::value::RawValue>, String)>,
    #[serde(
        default,
        deserialize_with = "present_unit",
        skip_serializing_if = "Option::is_none"
    )]
    unit: Option<Box<serde_json::value::RawValue>>,
    optimization: String,
    fairness: Vec<Box<serde_json::value::RawValue>>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    timed: Option<WireTimedObjective>,
}

#[derive(Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
struct WireTimedObjective {
    route: String,
    unit: Box<serde_json::value::RawValue>,
    scale: String,
    form: String,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    chain: Option<WireChain>,
}

#[derive(Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
struct WireChain {
    initial: u32,
    value: WireRational,
    states: Vec<WireChainState>,
}

#[derive(Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
struct WireChainState {
    state: String,
    delay: WireRational,
    action: String,
    branches: Vec<WireChainBranch>,
    goal: bool,
}

#[derive(Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
struct WireChainBranch {
    target: u32,
    probability: WireRational,
}

fn read_chain(
    wire: WireChain,
    bits: u64,
    meter: &ProbabilityCheck<'_>,
    cancel: &Cancel,
) -> Result<TimedChain, ProbabilityDocumentError> {
    let mut states = Vec::with_capacity(wire.states.len());
    for state in wire.states {
        poll(cancel)?;
        let mut branches = Vec::with_capacity(state.branches.len());
        for branch in state.branches {
            branches.push(TimedChainBranch {
                target: branch.target,
                probability: ratio(branch.probability, bits, meter, cancel)?,
            });
        }
        states.push(TimedChainState {
            state: state.state,
            delay: reward_ratio(state.delay, bits, true, meter, cancel)?,
            action: state.action,
            branches,
            goal: state.goal,
        });
    }
    Ok(TimedChain {
        initial: wire.initial,
        value: reward_ratio(wire.value, bits, true, meter, cancel)?,
        states,
    })
}

/// A bounded copy of a timed objective, its refuting chain included.
pub(crate) fn copy_timed_objective(
    objective: &TimedProbabilityObjective,
    meter: &ProbabilityCheck<'_>,
) -> Result<TimedProbabilityObjective, ProbabilityDocumentError> {
    let chain = match &objective.chain {
        None => None,
        Some(chain) => {
            let mut states = Vec::new();
            meter.kernel(crate::certificate::exact_ops::growth(
                &mut states,
                chain.states.len(),
                meter,
            ))?;
            for state in &chain.states {
                let mut branches = Vec::new();
                meter.kernel(crate::certificate::exact_ops::growth(
                    &mut branches,
                    state.branches.len(),
                    meter,
                ))?;
                for branch in &state.branches {
                    branches.push(TimedChainBranch {
                        target: branch.target,
                        probability: meter.copy(&branch.probability)?,
                    });
                }
                states.push(TimedChainState {
                    state: state.state.clone(),
                    delay: meter.copy(&state.delay)?,
                    action: state.action.clone(),
                    branches,
                    goal: state.goal,
                });
            }
            Some(TimedChain {
                initial: chain.initial,
                value: meter.copy(&chain.value)?,
                states,
            })
        }
    };
    Ok(TimedProbabilityObjective {
        route: objective.route,
        unit: objective.unit.clone(),
        scale: objective.scale,
        form: objective.form,
        chain,
    })
}

#[ix_trace_rs::string_edge]
#[implements("FR-203-AC-32", "FR-204-AC-21")]
fn read_timed_objective(
    wire: WireTimedObjective,
    bits: u64,
    meter: &ProbabilityCheck<'_>,
    cancel: &Cancel,
) -> Result<TimedProbabilityObjective, ProbabilityDocumentError> {
    let chain = wire
        .chain
        .map(|chain| read_chain(chain, bits, meter, cancel))
        .transpose()?;
    let route = match wire.route.as_str() {
        "digital" => TimedProbabilityRoute::Digital,
        "region" => TimedProbabilityRoute::Region,
        _ => return Err(ProbabilityDocumentError::MalformedMember("objective")),
    };
    let scale = wire
        .scale
        .parse::<u64>()
        .ok()
        .filter(|scale| *scale > 0)
        .filter(|scale| scale.to_string() == wire.scale)
        .ok_or(ProbabilityDocumentError::MalformedMember("objective"))?;
    let form = match wire.form.as_str() {
        "reach" => TimedProbabilityForm::Reach,
        "until" => TimedProbabilityForm::Until,
        "always" => TimedProbabilityForm::Always,
        "deadline" => TimedProbabilityForm::Deadline,
        "bounded-window" => TimedProbabilityForm::BoundedWindow,
        "expected-elapsed" => TimedProbabilityForm::ExpectedElapsed,
        "elapsed-quantile" => TimedProbabilityForm::ElapsedQuantile,
        "bounded-measure" => TimedProbabilityForm::BoundedMeasure,
        "time-window-measure" => TimedProbabilityForm::TimeWindowMeasure,
        _ => return Err(ProbabilityDocumentError::MalformedMember("objective")),
    };
    let unit = read_timed_unit(wire.unit.get(), meter)?;
    Ok(TimedProbabilityObjective {
        route,
        unit,
        scale,
        form,
        chain,
    })
}

fn read_timed_unit(
    bytes: &str,
    meter: &ProbabilityCheck<'_>,
) -> Result<filament_exact::NodeKey, ProbabilityDocumentError> {
    let unit: Value = serde_json::from_str(bytes)
        .map_err(|_| ProbabilityDocumentError::MalformedMember("objective"))?;
    let Some(parts) = unit.as_array().filter(|parts| parts.len() == 2) else {
        return Err(ProbabilityDocumentError::MalformedMember("objective"));
    };
    if parts[0] != "declared" {
        return Err(ProbabilityDocumentError::MalformedMember("objective"));
    }
    let unit =
        fsl_foundation::node_wire::node_key_from_json(&parts[1], meter.bounds(), meter.storage())
            .map_err(|stop| match stop {
            filament_exact::Stop::Semantic(_) => {
                ProbabilityDocumentError::MalformedMember("objective")
            }
            stop => meter.stop_error(stop),
        })?;
    Ok(unit)
}

/// Read the same declared-unit descriptor with the original caller's native
/// identity admission, without constructing a recursive JSON value tree.
#[implements("FR-921-AC-33", "FSpec-FR-725-AC-14")]
fn read_timed_unit_with_budget(
    bytes: &str,
    admission: &mut ProbabilityKeyAdmission<'_, '_>,
) -> Result<filament_exact::NodeKey, ProbabilityDocumentError> {
    let malformed = || ProbabilityDocumentError::MalformedMember("objective");
    admission
        .work(u64::try_from(bytes.len()).unwrap_or(u64::MAX))
        .map_err(|_| admission.denied())?;
    admission
        .reserve(bytes.len().saturating_mul(2))
        .map_err(|_| admission.denied())?;
    let (tag, node): (&str, Box<serde_json::value::RawValue>) =
        serde_json::from_str(bytes).map_err(|_| malformed())?;
    if tag != "declared" {
        return Err(malformed());
    }
    let (bounds, storage) = admission.bounds();
    fsl_foundation::node_wire::node_key_from_text(node.get(), bounds, storage).map_err(|stop| {
        match stop {
            filament_exact::Stop::Semantic(_) => malformed(),
            other => admission.stop_error(other),
        }
    })
}

fn present_unit<'de, D: serde::Deserializer<'de>>(
    deserializer: D,
) -> Result<Option<Box<serde_json::value::RawValue>>, D::Error> {
    Box::<serde_json::value::RawValue>::deserialize(deserializer).map(Some)
}
#[derive(Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
struct WireRational<N = String, D = String> {
    numerator: N,
    denominator: D,
}
#[derive(Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
struct WireValue<S = String, V = WireRational> {
    state: S,
    value: V,
}
#[derive(Serialize, Deserialize)]
#[serde(untagged)]
enum WireExpectedValue {
    Rational(WireRational),
    PositiveInfinity(WirePositiveInfinity),
}
#[derive(Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
struct WirePositiveInfinity {
    positive_infinity: bool,
}
#[derive(Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
struct WireRank<S = String, R = u64> {
    state: S,
    rank: R,
}

/// Writes one wire member value to the canonical writer. A wire struct declared
/// once is read by deserializing it and written by filling it with borrowed leaves
/// and calling `emit`, so the writer cannot drift from the reader's member set.
trait Emit {
    fn emit<S: filament_canonical::Sink + ?Sized>(
        &self,
        writer: &mut filament_canonical::Writer<'_, S>,
    ) -> Result<(), filament_canonical::Error>;
}
fn member<S: filament_canonical::Sink + ?Sized, T: Emit + ?Sized>(
    writer: &mut filament_canonical::Writer<'_, S>,
    name: &str,
    value: &T,
) -> Result<(), filament_canonical::Error> {
    writer.name(name)?;
    value.emit(writer)
}
impl Emit for str {
    fn emit<S: filament_canonical::Sink + ?Sized>(
        &self,
        writer: &mut filament_canonical::Writer<'_, S>,
    ) -> Result<(), filament_canonical::Error> {
        writer.string(self)
    }
}
impl Emit for u64 {
    fn emit<S: filament_canonical::Sink + ?Sized>(
        &self,
        writer: &mut filament_canonical::Writer<'_, S>,
    ) -> Result<(), filament_canonical::Error> {
        writer.integer(i128::from(*self))
    }
}
impl Emit for u32 {
    fn emit<S: filament_canonical::Sink + ?Sized>(
        &self,
        writer: &mut filament_canonical::Writer<'_, S>,
    ) -> Result<(), filament_canonical::Error> {
        writer.integer(i128::from(*self))
    }
}
impl<T: Emit + ?Sized> Emit for &T {
    fn emit<S: filament_canonical::Sink + ?Sized>(
        &self,
        writer: &mut filament_canonical::Writer<'_, S>,
    ) -> Result<(), filament_canonical::Error> {
        (**self).emit(writer)
    }
}
impl<T: Emit> Emit for Option<T> {
    fn emit<S: filament_canonical::Sink + ?Sized>(
        &self,
        writer: &mut filament_canonical::Writer<'_, S>,
    ) -> Result<(), filament_canonical::Error> {
        match self {
            Some(value) => value.emit(writer),
            None => writer.null(),
        }
    }
}
impl<A: Emit, B: Emit> Emit for (A, B) {
    fn emit<S: filament_canonical::Sink + ?Sized>(
        &self,
        writer: &mut filament_canonical::Writer<'_, S>,
    ) -> Result<(), filament_canonical::Error> {
        writer.begin_array()?;
        self.0.emit(writer)?;
        self.1.emit(writer)?;
        writer.end_array()
    }
}
impl<N: Emit, M: Emit, O: Emit> Emit for WireIdentity<N, M, O> {
    fn emit<S: filament_canonical::Sink + ?Sized>(
        &self,
        writer: &mut filament_canonical::Writer<'_, S>,
    ) -> Result<(), filament_canonical::Error> {
        writer.begin_object()?;
        member(writer, "model", &self.model)?;
        member(writer, "node_id", &self.node_id)?;
        member(writer, "ordinal", &self.ordinal)?;
        writer.end_object()
    }
}
impl<N: Emit, D: Emit> Emit for WireRational<N, D> {
    fn emit<S: filament_canonical::Sink + ?Sized>(
        &self,
        writer: &mut filament_canonical::Writer<'_, S>,
    ) -> Result<(), filament_canonical::Error> {
        writer.begin_object()?;
        member(writer, "denominator", &self.denominator)?;
        member(writer, "numerator", &self.numerator)?;
        writer.end_object()
    }
}
impl<St: Emit, V: Emit> Emit for WireValue<St, V> {
    fn emit<S: filament_canonical::Sink + ?Sized>(
        &self,
        writer: &mut filament_canonical::Writer<'_, S>,
    ) -> Result<(), filament_canonical::Error> {
        writer.begin_object()?;
        member(writer, "state", &self.state)?;
        member(writer, "value", &self.value)?;
        writer.end_object()
    }
}
impl<St: Emit, R: Emit> Emit for WireRank<St, R> {
    fn emit<S: filament_canonical::Sink + ?Sized>(
        &self,
        writer: &mut filament_canonical::Writer<'_, S>,
    ) -> Result<(), filament_canonical::Error> {
        writer.begin_object()?;
        member(writer, "rank", &self.rank)?;
        member(writer, "state", &self.state)?;
        writer.end_object()
    }
}
#[derive(Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
struct WirePolicy {
    state: String,
    choice: Box<serde_json::value::RawValue>,
}
#[derive(Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
struct WireDocument {
    identity: WireIdentity,
    objective: WireObjective,
    kind: String,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    conditional: Option<ProbabilityConditional>,
    values: Vec<WireValue<String, WireExpectedValue>>,
    ranking: Vec<WireRank>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    policy: Option<Vec<WirePolicy>>,
}

mod conditional_wire;
pub(super) use conditional_wire::present_conditional_part;
pub use conditional_wire::ProbabilityConditional;
#[cfg(test)]
#[path = "document/conditional_wire/tests.rs"]
mod conditional_wire_tests;
fn poll(cancel: &Cancel) -> Result<(), ProbabilityDocumentError> {
    poll_cancel(cancel).map_err(Into::into)
}

#[derive(Clone, Copy, Eq, PartialEq)]
enum ProfileDispatch {
    Measure,
    Exact,
    Timed,
    ResetLongRun,
    GeneralLongRun,
    LongRun,
    CyclicMdp,
    CyclicMdpReward,
    BoundedFair,
    FairMdp,
    OnEach,
    OnEachWindow,
}

#[implements("FR-920-AC-12", "FR-921-AC-33")]
fn profile_dispatch(
    bytes: &[u8],
    limits: ProbabilityDocumentLimits,
    cancel: &Cancel,
) -> Result<ProfileDispatch, ProbabilityDocumentError> {
    poll(cancel)?;
    if u64::try_from(bytes.len()).unwrap_or(u64::MAX) > limits.bytes {
        return Err(exceeded(
            ProbabilityDocumentLimit::Bytes,
            limits.bytes,
            u64::try_from(bytes.len()).unwrap_or(u64::MAX),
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
    Ok(
        match parsed
            .root()
            .get("objective")
            .and_then(|node| node.get("profile"))
            .map(|node| node.node())
        {
            Some(filament_canonical::Node::String(profile)) if long_run::is_profile(profile) => {
                ProfileDispatch::LongRun
            }
            Some(filament_canonical::Node::String(measure::PROFILE)) => ProfileDispatch::Measure,
            Some(filament_canonical::Node::String(TIMED_PROFILE)) => {
                if matches!(
                    parsed
                        .root()
                        .get("objective")
                        .and_then(|node| node.get("timed"))
                        .and_then(|node| node.get("projection"))
                        .map(|node| node.node()),
                    Some(filament_canonical::Node::String(
                        "region-corner-envelope/v1"
                    ))
                ) {
                    ProfileDispatch::GeneralLongRun
                } else if matches!(
                    parsed.root().get("kind").map(|node| node.node()),
                    Some(filament_canonical::Node::String("long-run"))
                ) && matches!(
                    parsed
                        .root()
                        .get("objective")
                        .and_then(|node| node.get("timed"))
                        .and_then(|node| node.get("form"))
                        .map(|node| node.node()),
                    Some(filament_canonical::Node::String("delay-weighted-long-run"))
                ) {
                    ProfileDispatch::ResetLongRun
                } else {
                    ProfileDispatch::Timed
                }
            }
            Some(filament_canonical::Node::String(instances::PROFILE)) => ProfileDispatch::OnEach,
            Some(filament_canonical::Node::String(instances::WINDOW_PROFILE)) => {
                ProfileDispatch::OnEachWindow
            }
            Some(filament_canonical::Node::String(
                CYCLIC_MDP_PROFILE | CYCLIC_MDP_STATE_PROFILE,
            )) => ProfileDispatch::CyclicMdp,
            Some(filament_canonical::Node::String(CYCLIC_MDP_REWARD_PROFILE)) => {
                ProfileDispatch::CyclicMdpReward
            }
            Some(filament_canonical::Node::String(BOUNDED_FAIR_PROFILE)) => {
                ProfileDispatch::BoundedFair
            }
            Some(filament_canonical::Node::String(FAIR_MDP_PROFILE)) => ProfileDispatch::FairMdp,
            _ => ProfileDispatch::Exact,
        },
    )
}

/// Verify the fairness of a deterministic scheduler over an independently
/// reconstructed unbounded fair-MDP subject.
pub(super) fn fair_scheduler_is_fair(
    system: &ModelSystem<'_>,
    claims: &[CheckedProbabilisticClaim],
    item: &ObligationIdentity,
    rows: &[(ProbabilityProductKey, crate::ProductAction)],
    limits: ProbabilityDocumentLimits,
    cancel: &Cancel,
) -> Result<bool, ProbabilityDocumentError> {
    mdp::fair_scheduler_is_fair(system, claims, item, rows, limits, cancel)
}

fn canonical<T: Serialize>(value: &T, bytes: u64) -> Result<Vec<u8>, ProbabilityDocumentError> {
    let mut counter = EncodedSize {
        used: 0,
        bound: bytes,
        required: None,
    };
    if serde_json::to_writer(&mut counter, value).is_err() {
        return Err(match counter.required {
            Some(actual) => exceeded(ProbabilityDocumentLimit::Bytes, bytes, actual),
            None => ProbabilityDocumentError::Malformed,
        });
    }
    let encoded = serde_json::to_vec(value).map_err(|_| ProbabilityDocumentError::Malformed)?;
    let parsed = filament_canonical::read(&encoded, u64::MAX)
        .map_err(|_| ProbabilityDocumentError::Malformed)?;
    filament_canonical::to_vec(&parsed, filament_canonical::Limits::new(bytes)).map_err(|error| {
        match error {
            filament_canonical::Error::Limit(limit) => {
                exceeded(ProbabilityDocumentLimit::Bytes, limit.bound, limit.required)
            }
            _ => ProbabilityDocumentError::Malformed,
        }
    })
}

struct EncodedSize {
    used: u64,
    bound: u64,
    required: Option<u64>,
}

impl std::io::Write for EncodedSize {
    fn write(&mut self, bytes: &[u8]) -> std::io::Result<usize> {
        let required = self
            .used
            .saturating_add(u64::try_from(bytes.len()).unwrap_or(u64::MAX));
        if required > self.bound {
            self.required = Some(required);
            return Err(std::io::Error::other("certificate byte ceiling"));
        }
        self.used = required;
        Ok(bytes.len())
    }

    fn flush(&mut self) -> std::io::Result<()> {
        Ok(())
    }
}

fn exceeded(limit: ProbabilityDocumentLimit, bound: u64, actual: u64) -> ProbabilityDocumentError {
    ProbabilityDocumentError::Limit {
        limit,
        bound,
        actual,
    }
}

fn decode_key(
    text: &str,
    limits: ProbabilityDocumentLimits,
) -> Result<ProbabilityProductKey, ProbabilityDocumentError> {
    decode_key_with(text, limits, false)
}

fn decode_key_with(
    text: &str,
    limits: ProbabilityDocumentLimits,
    on_each: bool,
) -> Result<ProbabilityProductKey, ProbabilityDocumentError> {
    decode_key_admitting(text, limits, |parts| key::admit_parts(parts, on_each))
}

#[derive(Clone, Copy)]
enum KeyParts<T> {
    Legacy([T; 8]),
    Rooted([T; 9]),
}

impl<T> KeyParts<T> {
    #[implements("FR-196-AC-9", "FR-196-AC-18")]
    fn map<U>(self, map: impl FnMut(T) -> U) -> KeyParts<U> {
        match self {
            Self::Legacy(parts) => KeyParts::Legacy(parts.map(map)),
            Self::Rooted(parts) => KeyParts::Rooted(parts.map(map)),
        }
    }

    #[implements("FR-196-AC-9", "FR-196-AC-18")]
    fn as_slice(&self) -> &[T] {
        match self {
            Self::Legacy(parts) => parts,
            Self::Rooted(parts) => parts,
        }
    }
}

struct KeyTransport {
    bytes: Vec<u8>,
    document: filament_canonical::Document,
    parts: KeyParts<filament_canonical::NodeId>,
}

impl KeyTransport {
    #[implements("FR-196-AC-9", "FR-196-AC-18")]
    fn parts(&self) -> KeyParts<filament_canonical::NodeRef<'_>> {
        self.parts.map(|id| {
            self.document
                .node(id)
                .expect("transport parts name nodes in their own document")
        })
    }

    #[implements("FR-196-AC-9", "FR-196-AC-18")]
    fn into_key(self) -> ProbabilityProductKey {
        ProbabilityProductKey::from_canonical_bytes(self.bytes)
    }
}

#[implements("FR-920-AC-7")]
#[implements("FR-196-AC-9", "FR-196-AC-18")]
fn decode_key_admitting(
    text: &str,
    limits: ProbabilityDocumentLimits,
    admit: impl FnOnce(&[filament_canonical::NodeRef<'_>]) -> Result<(), ProbabilityDocumentError>,
) -> Result<ProbabilityProductKey, ProbabilityDocumentError> {
    let transport = read_key_transport(text, limits)?;
    admit(transport.parts().as_slice())?;
    Ok(transport.into_key())
}

#[implements("FR-920-AC-7")]
#[implements("FR-196-AC-9", "FR-196-AC-18")]
fn read_key_transport(
    text: &str,
    limits: ProbabilityDocumentLimits,
) -> Result<KeyTransport, ProbabilityDocumentError> {
    let bytes = URL_SAFE_NO_PAD
        .decode(text)
        .map_err(|_| ProbabilityDocumentError::Malformed)?;
    if URL_SAFE_NO_PAD.encode(&bytes) != text {
        return Err(ProbabilityDocumentError::Malformed);
    }
    let key = filament_canonical::read_bounded(&bytes, limits.bytes, limits.storage_bytes)
        .map_err(key_transport_read_error)?;
    if filament_canonical::to_vec(&key, filament_canonical::Limits::new(limits.bytes))
        .map_err(key_transport_write_error)?
        != bytes
    {
        return Err(ProbabilityDocumentError::Noncanonical);
    }
    let filament_canonical::Node::Array(parts) = key.root().node() else {
        return Err(ProbabilityDocumentError::Malformed);
    };
    let part_ids = {
        let count = parts.len();
        if count != 8 && count != 9 {
            return Err(ProbabilityDocumentError::Unsupported);
        }
        let mut parts = parts;
        let first = parts
            .next()
            .expect("the checked transport has at least eight parts");
        if !matches!(
            first.node(),
            filament_canonical::Node::String("filament.probability-product-key/v1")
        ) {
            return Err(ProbabilityDocumentError::Unsupported);
        }
        let mut parts = std::iter::once(first).chain(parts);
        let mut next = || parts.next().expect("the transport arity was checked").id();
        if count == 8 {
            KeyParts::Legacy(std::array::from_fn(|_| next()))
        } else {
            KeyParts::Rooted(std::array::from_fn(|_| next()))
        }
    };
    Ok(KeyTransport {
        bytes,
        document: key,
        parts: part_ids,
    })
}

#[implements("FR-259-AC-8", "FR-259-AC-7")]
fn key_transport_read_error(error: filament_canonical::ReadError) -> ProbabilityDocumentError {
    match error {
        filament_canonical::ReadError::Limit(limit) => exceeded(
            if limit.kind == filament_canonical::LimitKind::InputBytes {
                ProbabilityDocumentLimit::Bytes
            } else {
                ProbabilityDocumentLimit::StorageBytes
            },
            limit.bound,
            limit.required,
        ),
        filament_canonical::ReadError::Allocation { requested } => {
            ProbabilityDocumentError::KeyEncoding(
                fsl_foundation::diagnostic::EncodingRefusal::Allocation { requested },
            )
        }
        _ => ProbabilityDocumentError::Malformed,
    }
}

#[implements("FR-259-AC-8", "FR-259-AC-7")]
fn key_transport_write_error(error: filament_canonical::Error) -> ProbabilityDocumentError {
    match error {
        filament_canonical::Error::Limit(limit) => {
            exceeded(ProbabilityDocumentLimit::Bytes, limit.bound, limit.required)
        }
        filament_canonical::Error::Allocation { requested } => {
            ProbabilityDocumentError::KeyEncoding(
                fsl_foundation::diagnostic::EncodingRefusal::Allocation { requested },
            )
        }
        _ => ProbabilityDocumentError::Malformed,
    }
}

fn ordered(
    keys: impl IntoIterator<Item = ProbabilityProductKey>,
) -> Result<Vec<ProbabilityProductKey>, ProbabilityDocumentError> {
    let mut result = Vec::new();
    for key in keys {
        if result.last().is_some_and(|previous| previous >= &key) {
            return Err(ProbabilityDocumentError::Malformed);
        }
        result.push(key);
    }
    Ok(result)
}

fn ratio(
    wire: WireRational,
    bits: u64,
    meter: &ProbabilityCheck<'_>,
    cancel: &Cancel,
) -> Result<Rational, ProbabilityDocumentError> {
    ratio_checked(wire, bits, meter, cancel, true)
}

fn reward_ratio(
    wire: WireRational,
    bits: u64,
    reward: bool,
    meter: &ProbabilityCheck<'_>,
    cancel: &Cancel,
) -> Result<Rational, ProbabilityDocumentError> {
    if !reward {
        return ratio(wire, bits, meter, cancel);
    }
    let value = ratio_checked(wire, bits, meter, cancel, false)?;
    if value.numerator().is_negative() {
        return Err(ProbabilityDocumentError::Malformed);
    }
    Ok(value)
}

/// FR-877: a quantile transform value `E[[activated] * ([M <= c] - q)]` lies in
/// `[-1, 1]`.
fn signed_unit_ratio(
    wire: WireRational,
    bits: u64,
    meter: &ProbabilityCheck<'_>,
    cancel: &Cancel,
) -> Result<Rational, ProbabilityDocumentError> {
    let value = ratio_checked(wire, bits, meter, cancel, false)?;
    if meter.lt(&value, &meter.integer(-1)?)? || meter.gt(&value, &meter.integer(1)?)? {
        return Err(ProbabilityDocumentError::Malformed);
    }
    Ok(value)
}

fn ratio_checked(
    wire: WireRational,
    bits: u64,
    meter: &ProbabilityCheck<'_>,
    cancel: &Cancel,
    probability: bool,
) -> Result<Rational, ProbabilityDocumentError> {
    read_ratio(wire, bits, meter, cancel, probability, None)
}

#[implements("FR-201-AC-11")]
fn read_ratio(
    wire: WireRational,
    bits: u64,
    meter: &ProbabilityCheck<'_>,
    cancel: &Cancel,
    probability: bool,
    hint: Option<&Rational>,
) -> Result<Rational, ProbabilityDocumentError> {
    for (index, text) in [&wire.numerator, &wire.denominator].into_iter().enumerate() {
        let text = if index == 0 && !probability {
            text.strip_prefix('-').unwrap_or(text)
        } else {
            text.as_str()
        };
        if text.is_empty()
            || !text.bytes().all(|byte| byte.is_ascii_digit())
            || text.len() > 1 && text.starts_with('0')
        {
            return Err(ProbabilityDocumentError::Malformed);
        }
        let digits = u64::try_from(text.len()).unwrap_or(u64::MAX);
        // 10^(d-1) >= 8^(d-1), so d digits require at least 3(d-1)+1 bits.
        // Single digits use the kernel's inline parser without large storage.
        let minimum_bits = digits.saturating_sub(1).saturating_mul(3).saturating_add(1);
        if minimum_bits > bits && digits > 1 {
            return Err(ProbabilityDocumentError::IntegerText {
                bit_bound: bits,
                decimal_digits: digits,
            });
        }
    }
    // A canonical spelling is the one the kernel reads; any other is malformed.
    let numerator = canonical_integer(&wire.numerator, bits, meter)?;
    let denominator = canonical_integer(&wire.denominator, bits, meter)?;
    if denominator <= Integer::from(0_i64) {
        return Err(ProbabilityDocumentError::Malformed);
    }
    if numerator.magnitude_bits() > bits || denominator.magnitude_bits() > bits {
        return Err(exceeded(
            ProbabilityDocumentLimit::RationalBits,
            bits,
            numerator.magnitude_bits().max(denominator.magnitude_bits()),
        ));
    }
    poll(cancel)?;
    // A typed rational proves only that this exact pair is reduced. The
    // reader still admits both wire integers and owns the retained copy.
    let value = match hint {
        Some(value) if value.numerator() == &numerator && value.denominator() == &denominator => {
            meter.copy(value)?
        }
        _ => meter.ratio(&numerator, &denominator)?,
    };
    // A reducible fraction is not its canonical spelling.
    if *value.numerator() != numerator
        || *value.denominator() != denominator
        || probability
            && (value.numerator().is_negative() || meter.gt(&value, &meter.integer(1)?)?)
    {
        return Err(ProbabilityDocumentError::Malformed);
    }
    Ok(value)
}

/// A wire read of one document member: a semantic refusal of the spelling
/// is that member malformed, and a bound stop keeps its record.
pub(super) fn wire_member<T>(
    read: Result<T, filament_exact::Stop>,
    member: &'static str,
    meter: &ProbabilityCheck<'_>,
) -> Result<T, ProbabilityDocumentError> {
    read.map_err(|stop| match stop {
        filament_exact::Stop::Semantic(_) => ProbabilityDocumentError::MalformedMember(member),
        stop => meter.stop_error(stop),
    })
}

/// A wire read under the check: a semantic refusal of the spelling is
/// malformed, and a bound stop keeps its record.
pub(super) fn wire_read<T>(
    read: Result<T, filament_exact::Stop>,
    meter: &ProbabilityCheck<'_>,
) -> Result<T, ProbabilityDocumentError> {
    read.map_err(|stop| match stop {
        filament_exact::Stop::Semantic(_) => ProbabilityDocumentError::Malformed,
        stop => meter.stop_error(stop),
    })
}

/// The integer a document spells in canonical decimal; a non-canonical
/// spelling is malformed, and a bound stop keeps its record.
fn canonical_integer(
    text: &str,
    bits: u64,
    meter: &ProbabilityCheck<'_>,
) -> Result<Integer, ProbabilityDocumentError> {
    Integer::parse_canonical(text, meter.bounds(), meter.storage()).map_err(|stop| match stop {
        filament_exact::Stop::Semantic(filament_exact::SemanticStop::IntegerSpelling) => {
            ProbabilityDocumentError::Malformed
        }
        // A refusal at the document's own scalar ceiling is that ceiling's
        // limit; a narrower caller check keeps its stop record.
        filament_exact::Stop::ValueLimit {
            limit: filament_exact::LimitKind::IntegerBits,
            bound,
            needed,
        } if bound == bits => exceeded(
            ProbabilityDocumentLimit::RationalBits,
            bound,
            match needed {
                filament_exact::Needed::Exact(n) | filament_exact::Needed::AtLeast(n) => n,
                filament_exact::Needed::Unrepresentable => u64::MAX,
            },
        ),
        stop => meter.stop_error(stop),
    })
}

/// Read strictly canonical bytes without normalizing malformed evidence.
/// This admits representation only; acceptance requires checking a subject.
pub fn read_probability_certificate(
    bytes: &[u8],
    limits: ProbabilityDocumentLimits,
    cancel: &Cancel,
) -> Result<ProbabilityCertificateDocument, ProbabilityDocumentError> {
    let own_bounds = ProbabilityBounds::new(&limits, cancel);
    let own_check = ProbabilityCheck::start(&own_bounds);
    read_document(bytes, limits, cancel, &own_check)
}

fn read_document(
    bytes: &[u8],
    limits: ProbabilityDocumentLimits,
    cancel: &Cancel,
    meter: &ProbabilityCheck<'_>,
) -> Result<ProbabilityCertificateDocument, ProbabilityDocumentError> {
    read_document_profile(bytes, limits, cancel, meter, false, None, &mut 0, None)
}

/// Cancellation-aware working-byte budget for the canonical reader.
struct CancellableReadReservation<'a, F> {
    cancel: &'a Cancel,
    bound: u64,
    charged: u64,
    refused: Option<u64>,
    after_charge: F,
}

impl<F: FnMut(u64)> filament_canonical::Reservation for CancellableReadReservation<'_, F> {
    fn reserve(&mut self, bytes: usize) -> Result<(), filament_canonical::ReservationDenied> {
        if self.cancel.poll() {
            return Err(filament_canonical::ReservationDenied);
        }
        let required = self
            .charged
            .saturating_add(u64::try_from(bytes).unwrap_or(u64::MAX));
        if required > self.bound {
            self.refused = Some(required);
            return Err(filament_canonical::ReservationDenied);
        }
        self.charged = required;
        (self.after_charge)(required);
        Ok(())
    }
}

fn read_canonical_certificate(
    bytes: &[u8],
    limits: ProbabilityDocumentLimits,
    cancel: &Cancel,
    after_charge: impl FnMut(u64),
) -> Result<filament_canonical::Document, ProbabilityDocumentError> {
    let mut reservation = CancellableReadReservation {
        cancel,
        bound: limits.storage_bytes,
        charged: 0,
        refused: None,
        after_charge,
    };
    match filament_canonical::read_with_reservation(bytes, limits.bytes, &mut reservation) {
        Ok(parsed) => {
            poll(cancel)?;
            Ok(parsed)
        }
        Err(filament_canonical::ReadError::ReservationDenied { .. }) => {
            poll(cancel)?;
            Err(exceeded(
                ProbabilityDocumentLimit::StorageBytes,
                limits.storage_bytes,
                reservation.refused.unwrap_or(u64::MAX),
            ))
        }
        Err(_) => Err(ProbabilityDocumentError::Malformed),
    }
}

#[allow(clippy::too_many_arguments)]
#[implements("FR-877-AC-6", "FR-921-AC-16")]
#[implements("FR-877-AC-5", "FR-877-AC-16")]
fn read_document_profile(
    bytes: &[u8],
    limits: ProbabilityDocumentLimits,
    cancel: &Cancel,
    meter: &ProbabilityCheck<'_>,
    cyclic_mdp: bool,
    fairness: Option<&mut Vec<fairness::Record>>,
    storage: &mut u64,
    positive_infinity_values: Option<&mut Vec<ProbabilityProductKey>>,
) -> Result<ProbabilityCertificateDocument, ProbabilityDocumentError> {
    read_document_profile_in_role(
        bytes,
        limits,
        cancel,
        meter,
        cyclic_mdp,
        fairness,
        storage,
        positive_infinity_values,
        false,
        RowHints::None,
    )
}

#[allow(clippy::too_many_arguments)]
#[ix_trace_rs::string_edge]
#[implements("FR-196-AC-15", "FR-921-AC-33", "FSpec-FR-725-AC-15")]
fn read_document_profile_in_role(
    bytes: &[u8],
    limits: ProbabilityDocumentLimits,
    cancel: &Cancel,
    meter: &ProbabilityCheck<'_>,
    cyclic_mdp: bool,
    fairness: Option<&mut Vec<fairness::Record>>,
    storage: &mut u64,
    positive_infinity_values: Option<&mut Vec<ProbabilityProductKey>>,
    general_activation: bool,
    hints: RowHints<'_>,
) -> Result<ProbabilityCertificateDocument, ProbabilityDocumentError> {
    let allow_fair = fairness.is_some();
    poll(cancel)?;
    if u64::try_from(bytes.len()).unwrap_or(u64::MAX) > limits.bytes {
        return Err(exceeded(
            ProbabilityDocumentLimit::Bytes,
            limits.bytes,
            u64::try_from(bytes.len()).unwrap_or(u64::MAX),
        ));
    }
    let parsed = if general_activation {
        let mut admission =
            ProbabilityKeyAdmission::new(meter, storage, limits.storage_bytes, cancel);
        // The certificate the caller keeps holds the decoded members.
        admission
            .reserve(bytes.len())
            .map_err(|_| admission.denied())?;
        admission
            .read_identity(
                bytes,
                filament_semantic_value::identity_limits::IdentityLimits {
                    input_bytes: limits.bytes,
                },
            )
            .map_err(|error| admission.refusal(error))?
    } else {
        read_canonical_certificate(bytes, limits, cancel, |_| {})?
    };
    // Catch cancellation requested after the reader's final growth charge
    // and before any decoded document member can be accepted or exposed.
    poll(cancel)?;
    let root = parsed.root();
    let objective = root.get("objective");
    let timed_fair_profile = allow_fair
        && matches!(
            objective
                .and_then(|node| node.get("profile"))
                .map(|node| node.node()),
            Some(filament_canonical::Node::String(TIMED_PROFILE))
        )
        && matches!(
            objective
                .and_then(|node| node.get("timed"))
                .and_then(|node| node.get("form"))
                .map(|node| node.node()),
            Some(filament_canonical::Node::String("expected-elapsed"))
        );
    let empty_array = |name: &str| match root.get(name).map(|node| node.node()) {
        Some(filament_canonical::Node::Array(mut values)) => values.next().is_none(),
        _ => false,
    };
    let vacuous_elapsed = matches!(
        root.get("kind").map(|node| node.node()),
        Some(filament_canonical::Node::String("conditional"))
    ) && matches!(
        root.get("conditional")
            .and_then(|node| node.get("mode"))
            .map(|node| node.node()),
        Some(filament_canonical::Node::String("vacuous"))
    ) && empty_array("values")
        && empty_array("ranking")
        && match objective
            .and_then(|node| node.get("targets"))
            .map(|node| node.node())
        {
            Some(filament_canonical::Node::Array(mut targets)) => targets.next().is_none(),
            _ => false,
        }
        && matches!(
            objective
                .and_then(|node| node.get("timed"))
                .and_then(|node| node.get("form"))
                .map(|node| node.node()),
            Some(filament_canonical::Node::String("elapsed-quantile"))
        );
    let outside_profile = matches!(root.get("kind").map(|node| node.node()), Some(filament_canonical::Node::String(kind)) if kind != "exact" && kind != "upper" && !(kind == "conditional" && vacuous_elapsed))
        || matches!(objective.and_then(|node| node.get("profile")).map(|node| node.node()), Some(filament_canonical::Node::String(profile)) if if cyclic_mdp { !matches!(profile, CYCLIC_MDP_PROFILE | CYCLIC_MDP_REWARD_PROFILE | CYCLIC_MDP_STATE_PROFILE) } else { !(allow_fair && matches!(profile, BOUNDED_FAIR_PROFILE | FAIR_MDP_PROFILE)) && profile != PROFILE && profile != STATE_PROFILE && profile != REWARD_PROFILE && profile != CYCLIC_PROFILE && profile != CYCLIC_REWARD_PROFILE && profile != CYCLIC_STATE_PROFILE && profile != TIMED_PROFILE })
        || matches!(objective.and_then(|node| node.get("event")).map(|node| node.node()), Some(filament_canonical::Node::String(event)) if !matches!(event, "until" | "always"))
        || matches!(objective.and_then(|node| node.get("optimization")).map(|node| node.node()), Some(filament_canonical::Node::String(operator)) if !matches!(operator, "minimum" | "maximum" | "workload" | "workload-minimum" | "workload-maximum"))
        || match objective
            .and_then(|node| node.get("fairness"))
            .map(|node| node.node())
        {
            Some(filament_canonical::Node::Array(mut items)) => {
                items.next().is_some()
                    && !(allow_fair
                        && matches!(
                            objective
                                .and_then(|node| node.get("profile"))
                                .map(|node| node.node()),
                            Some(filament_canonical::Node::String(
                                BOUNDED_FAIR_PROFILE | FAIR_MDP_PROFILE
                            ))
                        ))
                    && !timed_fair_profile
            }
            _ => false,
        };
    if outside_profile {
        let canonical =
            filament_canonical::to_vec(&parsed, filament_canonical::Limits::new(limits.bytes))
                .map_err(|_| ProbabilityDocumentError::Malformed)?;
        return Err(if canonical == bytes {
            ProbabilityDocumentError::Unsupported
        } else {
            ProbabilityDocumentError::Noncanonical
        });
    }
    if parsed.root().get("ranking").is_none() {
        return Err(ProbabilityDocumentError::MissingMember("ranking"));
    }
    if cyclic_mdp {
        mdp::member_shapes(&parsed, cancel, meter)?;
    }
    let root = parsed.root();
    let rows = [
        root.get("values"),
        root.get("ranking"),
        root.get("objective")
            .and_then(|objective| objective.get("failures")),
        root.get("objective")
            .and_then(|objective| objective.get("targets")),
    ]
    .into_iter()
    .filter_map(|node| match node?.node() {
        filament_canonical::Node::Array(items) => Some(items.count()),
        _ => None,
    })
    .max()
    .unwrap_or(0);
    if rows > limits.states {
        return Err(exceeded(
            ProbabilityDocumentLimit::States,
            u64::try_from(limits.states).unwrap_or(u64::MAX),
            u64::try_from(rows).unwrap_or(u64::MAX),
        ));
    }
    let fair_profile = matches!(
        objective
            .and_then(|node| node.get("profile"))
            .map(|node| node.node()),
        Some(filament_canonical::Node::String(
            BOUNDED_FAIR_PROFILE | FAIR_MDP_PROFILE
        ))
    ) || timed_fair_profile;
    if fair_profile {
        let mut admission =
            ProbabilityKeyAdmission::new(meter, storage, limits.storage_bytes, cancel);
        crate::ProbabilityKeyAdmission::work(
            &mut admission,
            u64::try_from(bytes.len()).unwrap_or(u64::MAX),
        )
        .map_err(|_| admission.denied())?;
        let shared = std::cell::RefCell::new(writer::Admission::with_used(
            limits.storage_bytes,
            cancel,
            *storage,
        ));
        let canonical = writer::encode_reserved(&parsed, limits.bytes, &shared)?;
        *storage = shared.borrow().used();
        if canonical != bytes {
            return Err(ProbabilityDocumentError::Noncanonical);
        }
    }
    if parsed.root().get("policy").is_some()
        && matches!(
            objective
                .and_then(|node| node.get("profile"))
                .map(|node| node.node()),
            Some(filament_canonical::Node::String(PROFILE))
        )
    {
        return Err(ProbabilityDocumentError::MalformedMember("policy"));
    }
    drop(parsed);
    let wire: WireDocument =
        serde_json::from_slice(bytes).map_err(|_| ProbabilityDocumentError::Malformed)?;
    if general_activation && wire.kind != "exact" {
        return Err(ProbabilityDocumentError::MalformedMember("kind"));
    }
    if !fair_profile && canonical(&wire, limits.bytes)? != bytes {
        return Err(ProbabilityDocumentError::Noncanonical);
    }
    // FR-877: an elapsed-quantile `>=` claim is certified by an `upper` document.
    if wire.kind == "upper"
        && wire
            .objective
            .timed
            .as_ref()
            .is_some_and(|timed| timed.form == "elapsed-quantile")
        && !matches!(
            wire.objective.optimization.as_str(),
            "maximum" | "workload-maximum"
        )
    {
        return Err(ProbabilityDocumentError::OptimizationMismatch);
    }
    let upper_kind = wire.kind == "upper"
        && matches!(
            wire.objective.optimization.as_str(),
            "maximum" | "workload-maximum"
        )
        && wire
            .objective
            .timed
            .as_ref()
            .is_some_and(|timed| timed.form == "elapsed-quantile");
    let timed_fair_profile = timed_fair_profile && !wire.objective.fairness.is_empty();
    let vacuous_kind = wire.kind == "conditional"
        && wire.conditional.as_ref().is_some_and(|conditional| {
            matches!(conditional, ProbabilityConditional::Vacuous)
                && wire.values.is_empty()
                && wire.ranking.is_empty()
                && wire.objective.targets.is_empty()
                && wire
                    .objective
                    .timed
                    .as_ref()
                    .is_some_and(|timed| timed.form == "elapsed-quantile")
        });
    if wire.kind == "conditional" && !vacuous_kind
        || wire.kind != "conditional" && wire.conditional.is_some()
    {
        return Err(ProbabilityDocumentError::MalformedMember("conditional"));
    }
    if wire.kind != "exact" && !upper_kind && !vacuous_kind
        || if cyclic_mdp {
            !matches!(
                wire.objective.profile.as_str(),
                CYCLIC_MDP_PROFILE | CYCLIC_MDP_REWARD_PROFILE | CYCLIC_MDP_STATE_PROFILE
            )
        } else {
            !matches!(
                wire.objective.profile.as_str(),
                PROFILE
                    | STATE_PROFILE
                    | REWARD_PROFILE
                    | CYCLIC_PROFILE
                    | CYCLIC_REWARD_PROFILE
                    | CYCLIC_STATE_PROFILE
                    | TIMED_PROFILE
            ) && !(allow_fair
                && matches!(
                    wire.objective.profile.as_str(),
                    BOUNDED_FAIR_PROFILE | FAIR_MDP_PROFILE
                ))
        }
        || !wire.objective.fairness.is_empty()
            && !matches!(
                wire.objective.profile.as_str(),
                BOUNDED_FAIR_PROFILE | FAIR_MDP_PROFILE
            )
            && !timed_fair_profile
    {
        return Err(ProbabilityDocumentError::Unsupported);
    }
    if matches!(
        wire.objective.profile.as_str(),
        BOUNDED_FAIR_PROFILE | FAIR_MDP_PROFILE
    ) || timed_fair_profile
    {
        let destination = fairness.ok_or(ProbabilityDocumentError::Unsupported)?;
        *destination = fairness::read(&wire.objective.fairness, limits, cancel, meter, storage)?;
        if destination.is_empty() {
            return Err(ProbabilityDocumentError::ObjectiveMismatch);
        }
        if wire.objective.optimization == "workload" {
            return Err(ProbabilityDocumentError::MalformedMember("objective"));
        }
    }
    let state_profile = wire.objective.profile == STATE_PROFILE;
    let cyclic_state_profile = matches!(
        wire.objective.profile.as_str(),
        CYCLIC_STATE_PROFILE | CYCLIC_MDP_STATE_PROFILE
    );
    let timed_profile = wire.objective.profile == TIMED_PROFILE;
    let reward_profile = matches!(
        wire.objective.profile.as_str(),
        REWARD_PROFILE | CYCLIC_REWARD_PROFILE | CYCLIC_MDP_REWARD_PROFILE
    );
    if (state_profile || cyclic_state_profile) != wire.objective.event.is_some()
        || state_profile != wire.objective.failures.is_some()
        || reward_profile != wire.objective.reward.is_some()
        || reward_profile != wire.objective.unit.is_some()
        || timed_profile != wire.objective.timed.is_some()
    {
        return Err(ProbabilityDocumentError::Malformed);
    }
    let timed = wire
        .objective
        .timed
        .map(|timed| read_timed_objective(timed, limits.scalar_bits, meter, cancel))
        .transpose()?;
    if timed
        .as_ref()
        .is_some_and(|objective| objective.form == TimedProbabilityForm::ElapsedQuantile)
        && wire.values.is_empty()
        && wire.ranking.is_empty()
        && !vacuous_kind
    {
        return Err(ProbabilityDocumentError::MalformedMember("kind"));
    }
    // A time-window-measure document is one activation's window product; its
    // keys carry the FR-196 instance and activation members (the outer
    // `timed-windows` document reads the same keys with `on_each`).
    let on_each_keys = timed
        .as_ref()
        .is_some_and(|objective| objective.form == TimedProbabilityForm::TimeWindowMeasure);
    let extended_timed_value_profile = timed
        .as_ref()
        .is_some_and(|objective| objective.form == TimedProbabilityForm::ExpectedElapsed);
    let signed_unit_profile = timed
        .as_ref()
        .is_some_and(|objective| objective.form == TimedProbabilityForm::ElapsedQuantile);
    let reward = match (wire.objective.reward, wire.objective.unit) {
        (Some((model, name)), Some(unit)) => Some(ProbabilityRewardObjective {
            model: wire_read(
                fsl_foundation::node_wire::node_key_from_text(
                    model.get(),
                    meter.bounds(),
                    meter.storage(),
                ),
                meter,
            )?,
            name: wire_read(
                filament_exact::Identifier::construct(name, meter.bounds(), meter.storage()),
                meter,
            )?,
            unit: unit::read(unit.get().as_bytes(), limits, cancel, meter)?,
        }),
        (None, None) => None,
        _ => return Err(ProbabilityDocumentError::Malformed),
    };
    let failures = ordered(
        wire.objective
            .failures
            .as_deref()
            .unwrap_or_default()
            .iter()
            .map(|key| {
                activation::decode_profile_key(
                    key,
                    limits,
                    cancel,
                    meter,
                    storage,
                    general_activation,
                    on_each_keys,
                )
            })
            .collect::<Result<Vec<_>, _>>()?,
    )?;
    if cyclic_mdp && !cyclic_state_profile && wire.objective.optimization == "workload" {
        return Err(ProbabilityDocumentError::Unsupported);
    }
    let optimization = match wire.objective.optimization.as_str() {
        "minimum" => ProbabilityObjective::Minimum,
        "maximum" => ProbabilityObjective::Maximum,
        "workload" => ProbabilityObjective::Workload,
        "workload-minimum" => ProbabilityObjective::WorkloadMinimum,
        "workload-maximum" => ProbabilityObjective::WorkloadMaximum,
        _ => return Err(ProbabilityDocumentError::Unsupported),
    };
    let node = wire_read(
        fsl_foundation::node_wire::node_key_from_text(
            wire.identity.node_id.get(),
            meter.bounds(),
            meter.storage(),
        ),
        meter,
    )?;
    let identity = ObligationIdentity::new(
        node,
        wire.identity.model.map(crate::ModelIdentity::new),
        wire.identity.ordinal,
    );
    let targets = ordered(
        wire.objective
            .targets
            .iter()
            .map(|key| {
                activation::decode_profile_key(
                    key,
                    limits,
                    cancel,
                    meter,
                    storage,
                    general_activation,
                    on_each_keys,
                )
            })
            .collect::<Result<Vec<_>, _>>()?,
    )?;
    if failures
        .iter()
        .any(|key| targets.binary_search(key).is_ok())
    {
        return Err(ProbabilityDocumentError::Malformed);
    }
    let mut values = Vec::new();
    let mut infinity_keys = Vec::new();
    let mut value_keys = Vec::new();
    for (index, row) in wire.values.into_iter().enumerate() {
        poll(cancel)?;
        let state = activation::decode_profile_key(
            &row.state,
            limits,
            cancel,
            meter,
            storage,
            general_activation,
            on_each_keys,
        )?;
        value_keys.push(state.clone());
        match row.value {
            WireExpectedValue::Rational(value) => {
                let value = if signed_unit_profile {
                    signed_unit_ratio(value, limits.scalar_bits, meter, cancel)?
                } else if !reward_profile && !extended_timed_value_profile {
                    let hint = match hints {
                        RowHints::None => None,
                        RowHints::Writer(rows) | RowHints::Checker(rows) => rows
                            .get(index)
                            .filter(|row| row.state == state)
                            .map(|row| &row.value),
                    };
                    let parsed = read_ratio(value, limits.scalar_bits, meter, cancel, true, hint)?;
                    #[cfg(feature = "test-support")]
                    ExactRowCounts::observe(|counts| match hints {
                        RowHints::None => {}
                        _ if hint != Some(&parsed) => counts.misses += 1,
                        RowHints::Writer(_) => counts.written += 1,
                        RowHints::Checker(_) => counts.checked += 1,
                    });
                    parsed
                } else {
                    reward_ratio(
                        value,
                        limits.scalar_bits,
                        reward_profile || extended_timed_value_profile,
                        meter,
                        cancel,
                    )?
                };
                values.push(ExactProbabilityValue { state, value });
            }
            WireExpectedValue::PositiveInfinity(marker)
                if !general_activation
                    && marker.positive_infinity
                    && wire.kind == "exact"
                    && reward_profile
                    && matches!(
                        wire.objective.profile.as_str(),
                        REWARD_PROFILE | CYCLIC_REWARD_PROFILE | CYCLIC_MDP_REWARD_PROFILE
                    ) =>
            {
                infinity_keys.push(state);
            }
            WireExpectedValue::PositiveInfinity(_) => {
                return Err(ProbabilityDocumentError::MalformedMember("values"));
            }
        }
    }
    // The activation role retains its original strict row ordering. The
    // ordinary mixed finite/infinite reward role checks its combined value keys.
    if general_activation {
        for pair in values.windows(2) {
            let mut admission =
                ProbabilityKeyAdmission::new(meter, storage, limits.storage_bytes, cancel);
            let order = {
                let scope = ModelKeyScope::new(
                    filament_semantic_value::identity_limits::IdentityLimits::default(),
                    meter.bounds(),
                    meter.storage(),
                );
                scope.compare(pair[0].state.as_bytes(), pair[1].state.as_bytes())
            };
            if !order.map_err(|error| admission.refusal(error))?.is_lt() {
                return Err(ProbabilityDocumentError::MalformedMember("values"));
            }
        }
    }
    ordered(value_keys).map_err(|error| {
        if cyclic_mdp {
            ProbabilityDocumentError::MalformedMember("values")
        } else {
            error
        }
    })?;
    if let Some(rows) = positive_infinity_values {
        *rows = infinity_keys;
    } else if !infinity_keys.is_empty() {
        return Err(ProbabilityDocumentError::MalformedMember("values"));
    }
    let mut ranking = Vec::new();
    for row in wire.ranking {
        poll(cancel)?;
        if row.rank > MAX_COUNT {
            return Err(ProbabilityDocumentError::Malformed);
        }
        ranking.push((
            activation::decode_profile_key(
                &row.state,
                limits,
                cancel,
                meter,
                storage,
                general_activation,
                on_each_keys,
            )?,
            row.rank,
        ));
    }
    ordered(ranking.iter().map(|(state, _)| state.clone())).map_err(|error| {
        if cyclic_mdp {
            ProbabilityDocumentError::MalformedMember("ranking")
        } else {
            error
        }
    })?;
    let policy_present = wire.policy.is_some();
    let mut policy = Vec::new();
    for row in wire.policy.unwrap_or_default() {
        poll(cancel)?;
        let state = activation::decode_profile_key(
            &row.state,
            limits,
            cancel,
            meter,
            storage,
            general_activation,
            on_each_keys,
        )?;
        let choice = row.choice.get().as_bytes().to_vec();
        let parsed = filament_canonical::read_bounded(&choice, limits.bytes, limits.storage_bytes)
            .map_err(|_| ProbabilityDocumentError::MalformedMember("policy"))?;
        let canonical =
            filament_canonical::to_vec(&parsed, filament_canonical::Limits::new(limits.bytes))
                .map_err(|_| ProbabilityDocumentError::MalformedMember("policy"))?;
        if canonical != choice {
            return Err(ProbabilityDocumentError::Noncanonical);
        }
        policy.push((state, choice));
    }
    ordered(policy.iter().map(|(state, _)| state.clone()))
        .map_err(|_| ProbabilityDocumentError::MalformedMember("policy"))?;
    poll(cancel)?;
    Ok(ProbabilityCertificateDocument {
        cyclic_dtmc: general_activation
            || matches!(
                wire.objective.profile.as_str(),
                CYCLIC_PROFILE | CYCLIC_REWARD_PROFILE | CYCLIC_STATE_PROFILE
            ),
        identity,
        targets,
        event: wire.objective.event,
        failures,
        reward,
        optimization,
        timed,
        values,
        ranking,
        policy: policy_present.then_some(policy),
    })
}

/// Write the single RFC 8785 representation admitted by the profile reader.
#[implements("FR-877-AC-6", "FR-921-AC-21")]
pub fn write_probability_certificate(
    document: &ProbabilityCertificateDocument,
    limits: ProbabilityDocumentLimits,
    cancel: &Cancel,
) -> Result<Vec<u8>, ProbabilityDocumentError> {
    writer::write(document, limits, cancel)
}

/// Write `document` with the already-derived fairness set `fairness` in its
/// objective, the single RFC 8785 representation the fair profile reader
/// admits (FR-201 "fairness records"). A pure codec: it derives nothing
/// from a claim, and the checker still reads the records against its own.
///
/// # Errors
/// `Malformed` for an empty fairness set; a record's encoding ceiling; or
/// the writer's refusal.
pub fn write_fair_probability_certificate(
    document: &ProbabilityCertificateDocument,
    fairness: &[FairnessRecord],
    limits: ProbabilityDocumentLimits,
    cancel: &Cancel,
) -> Result<Vec<u8>, ProbabilityDocumentError> {
    if fairness.is_empty() {
        return Err(ProbabilityDocumentError::Malformed);
    }
    fairness::admit_encoding(fairness, limits, cancel)?;
    writer::encode_fair_profile(document, limits, cancel, false, false, fairness, &[])
}

type SubjectGraph = (
    CheckerGraph,
    ProbabilityObjective,
    Bound,
    Option<BTreeMap<ProbabilityProductKey, u64>>,
    Option<ProbabilityStateEvent>,
    Vec<ProbabilityProductKey>,
    Option<super::reward::RewardGraph>,
    Option<super::cyclic::CapturedStates>,
);

/// The graph the checker rebuilds for `item`'s base. With `expand`, it is the
/// explored part of a partial product, those states and their successors,
/// which only a base `partial` admits.
#[implements("FR-203-AC-30", "FR-201-AC-66", "FR-201-AC-68")]
#[implements("FR-1042-AC-11", "FSpec-FR-412-AC-5")]
#[allow(clippy::too_many_arguments)]
fn subject_graph_with_identity(
    system: &ModelSystem<'_>,
    claims: &[CheckedProbabilisticClaim],
    item: &ObligationIdentity,
    limits: ProbabilityDocumentLimits,
    cancel: &Cancel,
    identity: filament_semantic_value::identity_limits::IdentityLimits,
    cyclic_dtmc: bool,
    allow_fair: bool,
    expand: Option<&BTreeSet<ProbabilityProductKey>>,
    meter: &ProbabilityCheck<'_>,
    storage: &mut u64,
    control: &super::reward::RewardControl<'_>,
) -> Result<SubjectGraph, ProbabilityDocumentError> {
    if !super::claims_match_evaluator(system, claims) {
        return Err(ProbabilityDocumentError::IdentityMismatch);
    }
    let claim = bind_claim(claims, item, cancel)?;
    if cyclic_dtmc
        && (!matches!(
            claim.form(),
            ProbForm::Reach {
                target: ReachTarget::Eventually(_)
                    | ReachTarget::Until(..)
                    | ReachTarget::Always(_),
                ..
            } | ProbForm::ExpectedReward { .. }
        ) || fsl_semantics::check::temporal_profile_from_identity(claim.profile().identity())
            != Some(filament_checked::model::temporal::TemporalProfile::InfiniteTrace))
    {
        return Err(ProbabilityDocumentError::Unsupported);
    }
    if (!claim.fairness().is_empty() && !allow_fair)
        || crate::probability_certificate::subject_clock(system, claim, meter)?
            != crate::probability_certificate::SubjectClock::Untimed
    {
        return Err(ProbabilityDocumentError::Unsupported);
    }
    if expand.is_some() && (allow_fair || !partial::admits(claim)) {
        return Err(ProbabilityDocumentError::Unsupported);
    }
    if allow_fair {
        fairness::admit(claim)?;
    }
    let bindings = claim_bindings(system, claim, meter.bounds(), meter.storage())?;
    let references = bindings
        .iter()
        .map(|binding| binding.reference.clone())
        .collect::<Vec<_>>();
    let mut issue = None;
    let reference = references.first();
    let workload = claim_workload(system, claim)?;
    if allow_fair {
        // The finite-prefix fairness rule presumes an admitted Markov subject.
        // This traversal checks model actions without evaluating the query.
        super::cyclic::enumerate_graph::<filament_checked::model::probabilistic::CheckedPredicate>(
            system, None, reference, workload, limits, cancel, identity, meter, storage, false,
            false,
        )?;
    }
    let mut state_event = None;
    let mut failures = Vec::new();
    let mut reward = None;
    let mut violated = None;
    let mut captured = None;
    let (bound, enumerated) = match &claim.form() {
        ProbForm::ExpectedReward {
            bound,
            reward: name,
            until,
        } => {
            if fsl_semantics::check::temporal_profile_from_identity(claim.profile().identity())
                != Some(filament_checked::model::temporal::TemporalProfile::InfiniteTrace)
            {
                return Err(ProbabilityDocumentError::Unsupported);
            }
            let result = super::reward::enumerate_bindings(
                system,
                claim,
                name,
                until,
                &references,
                workload,
                limits,
                cancel,
                identity,
                if cyclic_dtmc {
                    super::reward::RewardProfile::CyclicDtmc
                } else {
                    super::reward::RewardProfile::Acyclic
                },
                expand,
                meter,
                storage,
                control,
            )
            .map(|(graph, ranks, costs)| {
                reward = Some(costs);
                (graph, Some(ranks))
            });
            (bound, result)
        }
        ProbForm::Reach {
            bound,
            target: ReachTarget::Until(..) | ReachTarget::Always(_),
        } if cyclic_dtmc => {
            let result = super::cyclic_state::certificate_graph(
                system,
                claim,
                super::cyclic_state::Profile::Dtmc,
                reference,
                workload,
                limits,
                cancel,
                identity,
                meter,
                storage,
                &mut |_| Ok(()),
            )
            .and_then(|subject| {
                let bound = super::cyclic_state::violated_bound(bound, limits, cancel, meter)?;
                state_event = Some(subject.event);
                violated = Some((subject.objective, bound));
                Ok((subject.graph, subject.ranks))
            });
            (bound, result)
        }
        ProbForm::Reach {
            bound,
            target: target @ (ReachTarget::Until(..) | ReachTarget::Always(_)),
        } => {
            if fsl_semantics::check::temporal_profile_from_identity(claim.profile().identity())
                != Some(filament_checked::model::temporal::TemporalProfile::InfiniteTrace)
            {
                return Err(ProbabilityDocumentError::Unsupported);
            }
            let enumerated = super::state_predicate::enumerate(
                system,
                target,
                reference,
                workload,
                limits,
                cancel,
                meter,
                true,
                &mut |failure| {
                    issue = Some(failure);
                },
            )
            .map(|(event, graph, derived_failures)| {
                state_event = Some(event);
                failures = derived_failures;
                (graph, None)
            });
            (bound, enumerated)
        }
        ProbForm::Reach {
            bound,
            target: ReachTarget::Eventually(predicate),
        } if cyclic_dtmc => (
            bound,
            super::cyclic::enumerate(
                system,
                predicate,
                &references,
                workload,
                limits,
                cancel,
                identity,
                meter,
                storage,
                expand,
            )
            .map(|(graph, ranks)| (graph, Some(ranks))),
        ),
        ProbForm::Reach {
            bound,
            target: ReachTarget::Eventually(predicate),
        } => (bound, {
            if allow_fair {
                let states = super::cyclic::CapturedStates::default();
                let graph = super::cyclic::enumerate_graph_expanding_bindings(
                    system,
                    Some(predicate),
                    &references,
                    workload,
                    limits,
                    cancel,
                    identity,
                    meter,
                    storage,
                    true,
                    true,
                    Some(&states),
                    None,
                )?;
                captured = Some(states);
                Ok((graph, None))
            } else {
                super::cyclic::enumerate_graph_expanding_bindings(
                    system,
                    Some(predicate),
                    &references,
                    workload,
                    limits,
                    cancel,
                    identity,
                    meter,
                    storage,
                    true,
                    true,
                    None,
                    expand,
                )
                .map(|graph| (graph, None))
            }
        }),
        ProbForm::Probability {
            bound,
            event:
                filament_checked::model::probabilistic::Event::Formula {
                    formula,
                    timed_horizon: None,
                    ..
                },
        } => {
            let context = probabilistic_formula_monitor_context(system, claim, reference)?;
            (
                bound,
                if allow_fair {
                    super::bounded::enumerate_with_budget(
                        system,
                        formula,
                        &context,
                        reference,
                        workload,
                        limits,
                        cancel,
                        &mut |failure| {
                            issue = Some(failure);
                        },
                        meter,
                        storage,
                    )
                } else {
                    super::bounded::enumerate(
                        system,
                        formula,
                        &context,
                        reference,
                        workload,
                        limits,
                        cancel,
                        &mut |failure| {
                            issue = Some(failure);
                        },
                        meter,
                    )
                }
                .map(|(graph, ranks)| (graph, Some(ranks))),
            )
        }
        _ => return Err(ProbabilityDocumentError::Unsupported),
    };
    let (graph, bounded_ranks) =
        enumerated.map_err(|error| match issue {
            Some(issue) => ProbabilityDocumentError::Build(Box::new(issue))
                .retain_reference_output(system, meter.bounds(), meter.storage()),
            None => match error {
                ProbabilityDocumentError::Graph(ExactProbabilityGraphError::LimitReached) => {
                    let bound = u64::try_from(limits.states).unwrap_or(u64::MAX);
                    exceeded(
                        ProbabilityDocumentLimit::States,
                        bound,
                        bound.saturating_add(1),
                    )
                }
                ProbabilityDocumentError::Graph(ExactProbabilityGraphError::EdgeLimitReached) => {
                    let bound = u64::try_from(limits.edges).unwrap_or(u64::MAX);
                    exceeded(
                        ProbabilityDocumentLimit::Edges,
                        bound,
                        bound.saturating_add(1),
                    )
                }
                other => other,
            },
        })?;
    if reward.is_none() && !cyclic_dtmc {
        topological_order(&graph, cancel)?;
    }
    let (objective, bound) = match violated {
        Some(violated) => violated,
        None => (
            claim_objective(claim.scheduler(), bound),
            copy_bound(bound, meter)?,
        ),
    };
    Ok((
        graph,
        objective,
        bound,
        bounded_ranks,
        state_event,
        failures,
        reward,
        captured,
    ))
}

/// Whether `claim` asks for unbounded `eventually` reachability.
fn is_eventual_reach(claim: &CheckedProbabilisticClaim) -> bool {
    matches!(
        claim.form(),
        ProbForm::Reach {
            target: ReachTarget::Eventually(_),
            ..
        }
    )
}

fn target_keys(graph: &CheckerGraph) -> Vec<ProbabilityProductKey> {
    graph
        .states
        .iter()
        .filter(|(_, state)| state.terminal == Some(true))
        .map(|(key, _)| key.clone())
        .collect()
}

/// Read and independently check document evidence against a checked subject.
/// Identity is compared before enumeration; targets and operator come solely
/// from the checked claim. The opaque acceptance token is minted only after
/// coverage, required rank progress, Bellman equality and threshold checks.
///
/// The document is checked as the claim side
/// ([`check_probability_certificate_document_as`] with
/// [`CertificateRole::Claim`]).
#[implements("FR-201-AC-1")]
pub(crate) fn check_probability_certificate_document(
    system: &ModelSystem<'_>,
    claims: &[CheckedProbabilisticClaim],
    item: &ObligationIdentity,
    bytes: &[u8],
    limits: ProbabilityDocumentLimits,
    cancel: &Cancel,
) -> Result<ExactProbabilityCertificateCheck, ProbabilityDocumentError> {
    check_probability_certificate_document_as(
        system,
        claims,
        item,
        bytes,
        CertificateRole::Claim,
        limits,
        cancel,
    )
}

/// [`check_probability_certificate_document`] for a document offered in
/// `role` (FR-1042): a claim-side document meets its conditions and the
/// claim's threshold, and one of the wrong kind is rejected `Malformed` at
/// `kind`; a counterpart is a `lower` or `upper` document that meets its
/// conditions and no threshold.
#[implements("FR-1042-AC-1")]
pub(crate) fn check_probability_certificate_document_as(
    system: &ModelSystem<'_>,
    claims: &[CheckedProbabilisticClaim],
    item: &ObligationIdentity,
    bytes: &[u8],
    role: CertificateRole,
    limits: ProbabilityDocumentLimits,
    cancel: &Cancel,
) -> Result<ExactProbabilityCertificateCheck, ProbabilityDocumentError> {
    check_with_certificate_rows(system, claims, item, bytes, role, limits, cancel, None)
}

#[allow(clippy::too_many_arguments)]
#[implements("FR-201-AC-11")]
pub(super) fn check_with_certificate_rows(
    system: &ModelSystem<'_>,
    claims: &[CheckedProbabilisticClaim],
    item: &ObligationIdentity,
    bytes: &[u8],
    role: CertificateRole,
    limits: ProbabilityDocumentLimits,
    cancel: &Cancel,
    certificate: Option<&ExactProbabilityCertificate>,
) -> Result<ExactProbabilityCertificateCheck, ProbabilityDocumentError> {
    check_document_with_control(
        system,
        claims,
        item,
        bytes,
        role,
        limits,
        cancel,
        &super::reward::RewardControl::new(cancel),
        &fairness::Control::new(cancel),
        None,
        certificate.map_or(RowHints::None, |certificate| {
            RowHints::Checker(&certificate.values)
        }),
    )
}

/// Check a document while debiting the item's shared work allowance.
#[implements("FR-203-AC-30")]
#[allow(clippy::too_many_arguments)]
pub(crate) fn check_probability_certificate_document_as_with_work_scope(
    system: &ModelSystem<'_>,
    claims: &[CheckedProbabilisticClaim],
    item: &ObligationIdentity,
    bytes: &[u8],
    role: CertificateRole,
    limits: ProbabilityDocumentLimits,
    cancel: &Cancel,
    work: &ProbabilityCheck<'_>,
) -> Result<ExactProbabilityCertificateCheck, ProbabilityDocumentError> {
    check_document_with_control(
        system,
        claims,
        item,
        bytes,
        role,
        limits,
        cancel,
        &super::reward::RewardControl::new(cancel),
        &fairness::Control::new(cancel),
        Some(work),
        RowHints::None,
    )
}

/// Check the refuting chain of an expected-elapsed claim (FR-922 "Behavior"):
/// the checker rebuilds the chain from the stated delays, solves its value in
/// exact rationals and requires the stated value to equal it and to violate
/// the claim's bound. Returns the refuting value.
///
/// # Errors
/// [`ProbabilityDocumentError::Chain`] naming why the chain is refused, or the
/// admission, limit and cancellation errors of a value certificate.
#[implements("FR-922-AC-6", "FR-922-AC-7")]
pub(crate) fn check_timed_chain_refutation(
    system: &ModelSystem<'_>,
    claims: &[CheckedProbabilisticClaim],
    item: &ObligationIdentity,
    bytes: &[u8],
    limits: ProbabilityDocumentLimits,
    cancel: &Cancel,
    work: Option<&ProbabilityCheck<'_>>,
) -> Result<Rational, ProbabilityDocumentError> {
    timed::check_chain_refutation(system, claims, item, bytes, limits, cancel, work)
}

/// [`check_timed_chain_refutation`], returning the checker's acceptance as the
/// token a `refuted` record is built from.
///
/// # Errors
/// As [`check_timed_chain_refutation`].
#[implements("FR-922-AC-6", "FR-922-AC-7")]
pub(crate) fn reproduce_timed_chain_refutation(
    system: &ModelSystem<'_>,
    claims: &[CheckedProbabilisticClaim],
    item: &ObligationIdentity,
    bytes: &[u8],
    limits: ProbabilityDocumentLimits,
    cancel: &Cancel,
    work: Option<&ProbabilityCheck<'_>>,
) -> Result<ReproducedTimedChain, ProbabilityDocumentError> {
    check_timed_chain_refutation(system, claims, item, bytes, limits, cancel, work)
        .map(|value| ReproducedTimedChain::new(item.clone(), value))
}

/// Observe actual cyclic reward stages while retaining the caller's real control.
#[cfg(feature = "test-support")]
#[allow(clippy::too_many_arguments)]
pub(crate) fn check_cyclic_reward_probability_certificate_observing(
    system: &ModelSystem<'_>,
    claims: &[CheckedProbabilisticClaim],
    item: &ObligationIdentity,
    bytes: &[u8],
    limits: ProbabilityDocumentLimits,
    cancel: &Cancel,
    observe: &mut dyn FnMut(super::reward::RewardProbabilityPhase),
) -> Result<ExactProbabilityCertificateCheck, ProbabilityDocumentError> {
    let control = super::reward::RewardControl::observing(cancel, observe);
    check_document_with_control(
        system,
        claims,
        item,
        bytes,
        CertificateRole::Claim,
        limits,
        cancel,
        &control,
        &fairness::Control::new(cancel),
        None,
        RowHints::None,
    )
}

/// Observe the actual bounded fairness checker with caller cancellation tokens.
#[cfg(feature = "test-support")]
#[allow(clippy::too_many_arguments)]
pub(crate) fn check_bounded_fair_probability_certificate_observing(
    system: &ModelSystem<'_>,
    claims: &[CheckedProbabilisticClaim],
    item: &ObligationIdentity,
    bytes: &[u8],
    limits: ProbabilityDocumentLimits,
    cancel: &Cancel,
    observe: &mut dyn FnMut(BoundedFairProbabilityPhase),
) -> Result<ExactProbabilityCertificateCheck, ProbabilityDocumentError> {
    let control = fairness::Control::observing(cancel, observe);
    check_document_with_control(
        system,
        claims,
        item,
        bytes,
        CertificateRole::Claim,
        limits,
        cancel,
        &super::reward::RewardControl::new(cancel),
        &control,
        None,
        RowHints::None,
    )
}

#[allow(clippy::too_many_arguments)]
#[implements("FR-203-AC-30")]
#[implements("FR-1042-AC-36", "FR-1042-AC-37")]
fn check_document_with_control(
    system: &ModelSystem<'_>,
    claims: &[CheckedProbabilisticClaim],
    item: &ObligationIdentity,
    bytes: &[u8],
    role: CertificateRole,
    limits: ProbabilityDocumentLimits,
    cancel: &Cancel,
    control: &super::reward::RewardControl<'_>,
    fair_control: &fairness::Control<'_>,
    work: Option<&ProbabilityCheck<'_>>,
    hints: RowHints<'_>,
) -> Result<ExactProbabilityCertificateCheck, ProbabilityDocumentError> {
    let own_bounds = ProbabilityBounds::new(&limits, cancel);
    let own_check = ProbabilityCheck::start(&own_bounds);
    let result = (|| {
        let bound = match value_bounds::unwrap(bytes, limits, cancel) {
            Ok(bound) => bound,
            Err(error) => return document_admission_error(error),
        };
        let offer = Offer {
            side: bound.as_ref().map(|bound| bound.side),
            role,
            policy: bound.as_ref().and_then(|bound| bound.policy.as_deref()),
        };
        // Only a `lower` or `upper` document can be a value-bounds counterpart.
        if offer.side.is_none() && role == CertificateRole::Counterpart {
            return Ok(misplaced_kind());
        }
        let mut check = check_document_bytes(
            system,
            claims,
            item,
            bound.as_ref().map_or(bytes, |bound| bound.exact.as_slice()),
            offer,
            limits,
            cancel,
            control,
            fair_control,
            work,
            hints,
        )?;
        if let ExactProbabilityCertificateCheck::Accepted(accepted) = &mut check {
            if offer.side.is_some() {
                accepted.document = Some(bytes.into());
                accepted.bound = offer.side.map(Into::into);
            }
        }
        check = super::initial_roots::retain(check, system, claims, item, limits, cancel, work)?;
        if let ExactProbabilityCertificateCheck::Accepted(accepted) = &mut check {
            if let Some(bound) = &mut accepted.bound {
                let roots =
                    super::initial_roots::model_roots(system, claims, item, limits, cancel, work)?;
                bound.settlement = Some(super::CheckedBoundSettlement {
                    role,
                    identity: item.clone(),
                    roots: roots.into_iter().map(|root| root.key).collect(),
                });
            }
        }
        Ok(check)
    })();
    match work {
        Some(meter) => mdp::checker_admission_error(meter, limits, false, result),
        None => mdp::checker_admission_error(&own_check, limits, true, result),
    }
}

/// How a document is offered for checking (FR-1042): the bound side it
/// certifies (none for an exact document), the role it is checked in and its
/// unresolved policy hints.
#[derive(Clone, Copy)]
struct Offer<'a> {
    side: Option<SubsystemBoundKind>,
    role: CertificateRole,
    policy: Option<&'a [value_bounds::PolicyHint]>,
}

impl Offer<'_> {
    /// An exact document checked as the claim side.
    #[cfg(feature = "test-support")]
    fn exact() -> Self {
        Self {
            side: None,
            role: CertificateRole::Claim,
            policy: None,
        }
    }

    fn relation(self) -> ValueRelation {
        ValueRelation::of(self.side, self.role)
    }
}

#[allow(clippy::too_many_arguments)]
#[implements("FR-1042-AC-11", "FSpec-FR-412-AC-5")]
#[implements(
    "FR-203-AC-30",
    "FR-1042-AC-19",
    "FR-1042-AC-25",
    "FR-1042-AC-26",
    "FR-1042-AC-33",
    "FR-201-AC-66",
    "FR-201-AC-67",
    "FR-201-AC-68",
    "FR-1051-AC-24"
)]
#[implements("FR-1042-AC-34")]
#[implements("FR-921-AC-33")]
#[implements("FR-201-AC-36", "FR-201-AC-38", "FR-201-AC-91")]
#[implements("FR-196-AC-9")]
#[implements("FR-201-AC-21", "FR-201-AC-22")]
#[implements("FR-203-AC-24")]
fn check_document_bytes(
    system: &ModelSystem<'_>,
    claims: &[CheckedProbabilisticClaim],
    item: &ObligationIdentity,
    bytes: &[u8],
    offer: Offer<'_>,
    limits: ProbabilityDocumentLimits,
    cancel: &Cancel,
    control: &super::reward::RewardControl<'_>,
    fair_control: &fairness::Control<'_>,
    work: Option<&ProbabilityCheck<'_>>,
    hints: RowHints<'_>,
) -> Result<ExactProbabilityCertificateCheck, ProbabilityDocumentError> {
    let bound_side = offer.side;
    let dispatch = profile_dispatch(bytes, limits, cancel)?;
    if dispatch == ProfileDispatch::GeneralLongRun {
        if offer.policy.is_some() || offer.side.is_some() {
            return document_admission_error(ProbabilityDocumentError::MalformedMember("policy"));
        }
        return general_long_run::check(system, claims, item, bytes, limits, cancel, work);
    }
    // Only a cyclic MDP base resolves hints against its existential choices.
    if offer.policy.is_some()
        && !matches!(
            dispatch,
            ProfileDispatch::CyclicMdp | ProfileDispatch::FairMdp
        )
    {
        return document_admission_error(ProbabilityDocumentError::MalformedMember("policy"));
    }
    // FR-201 "Instancing outcomes": the certificate is read and its identity
    // compared first; the instancing outcomes follow, before the claim's form
    // is admitted or its kind compared with the certificate's.
    let identity = match certificate_identity(bytes, limits, cancel) {
        Ok(identity) => identity,
        Err(error) => return document_admission_error(error),
    };
    if identity != *item || !super::claims_match_evaluator(system, claims) {
        return Err(ProbabilityDocumentError::IdentityMismatch);
    }
    let claim = bind_claim(claims, item, cancel)?;
    let own_bounds = ProbabilityBounds::new(&limits, cancel);
    let outcome = ProbabilityCheck::within(work, &own_bounds, |meter| {
        instancing_outcome(system, claim, &mut meter.ctx_mut())
    })?;
    if let Some(outcome) = outcome {
        return Ok(outcome);
    }
    match dispatch {
        ProfileDispatch::Measure => {
            return measure::check(
                system,
                claims,
                item,
                bytes,
                measure::CheckOptions {
                    partial_lower: false,
                    bound_side,
                    role: offer.role,
                    limits,
                    cancel,
                    work,
                },
            );
        }
        ProfileDispatch::Timed => {
            return timed::check(
                system,
                claims,
                item,
                bytes,
                offer.relation(),
                limits,
                cancel,
                work,
            );
        }
        ProfileDispatch::ResetLongRun => {
            return reset_long_run::check(system, claims, item, bytes, limits, cancel, work);
        }
        ProfileDispatch::GeneralLongRun => {
            return general_long_run::check(system, claims, item, bytes, limits, cancel, work);
        }
        ProfileDispatch::OnEach => {
            return instances::check(system, claims, item, bytes, limits, cancel, work)
                .or_else(document_admission_error);
        }
        ProfileDispatch::OnEachWindow => {
            return instances::check_timed_windows(
                system, claims, item, bytes, limits, cancel, work,
            )
            .or_else(document_admission_error);
        }
        ProfileDispatch::LongRun => {
            return long_run::check(system, claims, item, bytes, limits, cancel, work);
        }
        ProfileDispatch::CyclicMdp | ProfileDispatch::CyclicMdpReward => {
            return mdp::check_with_reward_control(
                system, claims, item, bytes, offer, limits, cancel, control, work,
            );
        }
        ProfileDispatch::FairMdp => {
            if bound_side.is_some() {
                return mdp::check_with_value_bound_control(
                    system,
                    claims,
                    item,
                    bytes,
                    offer,
                    mdp::ValueBoundControl {
                        limits,
                        cancel,
                        reward: control,
                        work,
                    },
                );
            }
            return mdp::check_with_reward_control(
                system, claims, item, bytes, offer, limits, cancel, control, work,
            );
        }
        ProfileDispatch::Exact | ProfileDispatch::BoundedFair => {}
    }
    let own_bounds = ProbabilityBounds::new(&limits, cancel);
    ProbabilityCheck::within(work, &own_bounds, |meter| {
        fair_control.phase(fairness::BoundedFairProbabilityPhase::Intake)?;
        let mut fairness_records = Vec::new();
        let mut positive_infinity_values = Vec::new();
        let mut storage = 0;
        #[cfg(feature = "test-support")]
        if matches!(hints, RowHints::Checker(_)) {
            ExactRowCounts::observe(|counts| counts.checks += 1);
        }
        let document = match read_document_profile_in_role(
            bytes,
            limits,
            cancel,
            meter,
            false,
            Some(&mut fairness_records),
            &mut storage,
            Some(&mut positive_infinity_values),
            false,
            hints,
        ) {
            Ok(document) => document,
            Err(error) => return document_admission_error(error),
        };
        if &document.identity != item {
            return Err(ProbabilityDocumentError::IdentityMismatch);
        }
        let claim = bind_claim(claims, item, cancel)?;
        if fairness_records.is_empty() != claim.fairness().is_empty() {
            return Err(ProbabilityDocumentError::ObjectiveMismatch);
        }
        if !fairness_records.is_empty() {
            let expected = fairness::checked_with_control(
                system,
                claim,
                limits,
                cancel,
                meter,
                &mut storage,
                fair_control,
            )?;
            if !fairness::same(
                &expected,
                &fairness_records,
                limits,
                cancel,
                meter,
                &mut storage,
            )? {
                return Err(ProbabilityDocumentError::ObjectiveMismatch);
            }
        }
        fair_control.phase(fairness::BoundedFairProbabilityPhase::Graph)?;
        let mut explored = bound_side == Some(SubsystemBoundKind::Lower)
            && offer.role == CertificateRole::Claim
            && fairness_records.is_empty()
            && partial::admits(claim);
        let mut found = None;
        let before_named = storage;
        if explored {
            let bound = u64::try_from(limits.states).unwrap_or(u64::MAX);
            let named = partial::explored_subject(
                system,
                claims,
                item,
                limits,
                cancel,
                document.cyclic_dtmc,
                &document.values,
                &document.targets,
                exceeded(
                    ProbabilityDocumentLimit::States,
                    bound,
                    bound.saturating_add(1),
                ),
                meter,
                &mut storage,
                control,
            );
            // A cyclic expected-reward `lower` whose named states do not reach
            // every row it names is checked over its whole product, where an
            // omitted successor takes the base's least value 0 (FR-1042-AC-19);
            // the whole product then stops at `max_states` as before.
            let cyclic_reward =
                document.cyclic_dtmc && matches!(claim.form(), ProbForm::ExpectedReward { .. });
            match named {
                Err(ProbabilityDocumentError::Limit {
                    limit: ProbabilityDocumentLimit::States,
                    ..
                }) if cyclic_reward => {
                    // Working storage holds what is retained, so the discarded named
                    // graph is released; the work meter only accumulates, and the
                    // work the named attempt spent stays charged.
                    storage = before_named;
                    explored = false;
                }
                named => found = Some(named?),
            }
        }
        let subject = match found {
            Some(subject) => subject,
            None => subject_graph_with_identity(
                system,
                claims,
                item,
                limits,
                cancel,
                filament_semantic_value::identity_limits::IdentityLimits::default(),
                document.cyclic_dtmc,
                !fairness_records.is_empty(),
                None,
                meter,
                &mut storage,
                control,
            )?,
        };
        let (graph, objective, bound, bounded_ranks, event, failures, reward, _captured) = subject;
        if objective != document.optimization
            || target_keys(&graph) != document.targets
            || event != document.event
            || failures != document.failures
            || reward.as_ref().map(|reward| &reward.objective) != document.reward.as_ref()
        {
            return Err(ProbabilityDocumentError::ObjectiveMismatch);
        }
        // FR-1042: a bounded base's acyclic product bounds a value by the
        // one-step inequalities alone; an unbounded eventual chain, cyclic or
        // not, adds the `lower` document's progress ranking. An acyclic
        // `reachability/v1` base admits workload, minimum and maximum objectives;
        // `check_document_equalities` rederives the objective's one-step values.
        let acyclic_eventual = !document.cyclic_dtmc && is_eventual_reach(claim);
        let acyclic_state_predicate = !document.cyclic_dtmc && event.is_some();
        let bound_base = if document.cyclic_dtmc {
            event.is_none()
        } else {
            bounded_ranks.is_some() || acyclic_eventual || acyclic_state_predicate
        };
        let bounded_fair_bounds = bound_side.is_some() && dispatch == ProfileDispatch::BoundedFair;
        if bound_side.is_some()
            && (!bound_base || (!fairness_records.is_empty() && !bounded_fair_bounds))
        {
            return Err(ProbabilityDocumentError::Unsupported);
        }
        let relation = offer.relation();
        if relation.misplaced(&bound) {
            return Ok(misplaced_kind());
        }
        let ranks: BTreeMap<_, _> = document.ranking.into_iter().collect();
        if bound_side.is_none()
            && reward.is_some()
            && matches!(claim.form(), ProbForm::ExpectedReward { .. })
            && (document.cyclic_dtmc || graph.initial_states.len() != 1)
        {
            return check_dtmc_expected_reward_exact(
                &graph,
                objective,
                &bound,
                reward.as_ref().ok_or(ProbabilityDocumentError::Malformed)?,
                &document.values,
                &positive_infinity_values,
                &ranks,
                bytes,
                limits,
                cancel,
                meter,
                control,
            );
        }
        if !timed::formula_keys_admitted(
            &graph,
            &document.values,
            limits,
            cancel,
            meter,
            &mut storage,
        )? {
            return Ok(ExactProbabilityCertificateCheck::Rejected(
                ProbabilityCertificateRejection {
                    rule: ProbabilityCertificateRule::Malformed,
                    at: ProbabilityCertificateLocus::Member("values"),
                },
            ));
        }
        fair_control.phase(fairness::BoundedFairProbabilityPhase::Equality)?;
        let certificate = ExactProbabilityCertificate {
            values: document.values,
        };
        let (values, subset) = match certificate_values(
            &graph,
            &certificate,
            cancel,
            bound_side == Some(SubsystemBoundKind::Lower),
            meter,
        )? {
            CertificateValues::Complete(values) => (values, None),
            CertificateValues::Partial { values, named } => (values, Some(named)),
            CertificateValues::Rejected(rejection) => {
                return Ok(ExactProbabilityCertificateCheck::Rejected(rejection));
            }
        };
        // FR-1042 "Document": over the explored part, or a subset of the whole
        // graph, a ranking has rows for named states only.
        let partial = subset.is_some();
        let named = |key: &ProbabilityProductKey| match &subset {
            Some(keys) => keys.contains(key),
            None => values.contains_key(key),
        };
        if (explored || partial) && ranks.keys().any(|key| !named(key)) {
            return Ok(malformed_ranking());
        }
        let reward_upper = reward.is_some() && bound_side == Some(SubsystemBoundKind::Upper);
        let reward_lower = reward.is_some() && bound_side == Some(SubsystemBoundKind::Lower);
        let ranked =
            !reward_lower && (bound_side != Some(SubsystemBoundKind::Upper) || reward_upper);
        for (key, state) in graph
            .states
            .iter()
            .filter(|(key, _)| ranked && (!partial || named(key)))
        {
            if !ranks.contains_key(key) {
                return Ok(
                    if bounded_ranks.is_none()
                        && !document.cyclic_dtmc
                        && state.terminal.is_none()
                        && values.get(key).is_some_and(positive)
                    {
                        rejected(ProbabilityCertificateRule::RankMissing, key.clone())
                    } else {
                        malformed_ranking()
                    },
                );
            }
        }
        if ranked && !partial && ranks.len() != graph.states.len() {
            return Ok(malformed_ranking());
        }
        // The derived ranks are a whole graph's, and a subset `lower` carries
        // those of its named states. A cyclic reward ranks progress instead, and
        // so does a partial `lower` over a chain. Expected-reward `lower`
        // certificates need no ranking, whether they name the whole graph or a
        // partial graph (FR-1042 "Conditions"). No height is derivable past a
        // state the document does not name.
        let progress_ranked = reward.is_some() && document.cyclic_dtmc;
        let partial_unbounded = partial && (reward.is_some() || document.cyclic_dtmc);
        if let Some(expected) =
            bounded_ranks.filter(|_| ranked && !progress_ranked && !partial_unbounded)
        {
            for (key, actual) in expected.iter().filter(|(key, _)| !partial || named(key)) {
                poll(cancel)?;
                if ranks.get(key) != Some(actual) {
                    return Ok(rejected(
                        ProbabilityCertificateRule::RankBroken,
                        key.clone(),
                    ));
                }
            }
        }
        // An exact document and an unbounded `lower` document show progress at
        // every positive state; a bounded `lower` document's ranks are the
        // remaining horizon instead, and an `upper` document has no ranking.
        let progress_checked = match bound_side {
            None => true,
            Some(SubsystemBoundKind::Lower) => {
                (document.cyclic_dtmc && reward.is_none())
                    || acyclic_eventual
                    || acyclic_state_predicate
            }
            Some(SubsystemBoundKind::Upper) => reward_upper,
        };
        for (key, state) in graph
            .states
            .iter()
            .filter(|(key, _)| progress_checked && (!partial || named(key)))
        {
            poll(cancel)?;
            if partial && values.get(key).is_some_and(|value| value.is_zero()) {
                continue;
            }
            if document.cyclic_dtmc && reward.is_some() {
                control.phase(super::reward::RewardProbabilityPhase::Progress)?;
                let rank = ranks.get(key).ok_or(ProbabilityDocumentError::Malformed)?;
                let progress = reward_rank_progress(
                    state,
                    *rank,
                    &ranks,
                    subset.as_ref(),
                    None,
                    meter,
                    cancel,
                )?;
                if !progress {
                    return Ok(rejected(
                        ProbabilityCertificateRule::RankBroken,
                        key.clone(),
                    ));
                }
                continue;
            }
            if reward.is_some()
                || state.terminal.is_some()
                || values.get(key).is_some_and(|value| value.is_zero())
            {
                continue;
            }
            let rank = ranks.get(key).ok_or(ProbabilityDocumentError::Malformed)?;
            let progress = state.choices.iter().flatten().any(|edge| {
                positive(&edge.probability)
                    && values.get(&edge.target).is_some_and(positive)
                    && ranks
                        .get(&edge.target)
                        .is_some_and(|successor| successor < rank)
            });
            if !progress {
                return Ok(rejected(
                    ProbabilityCertificateRule::RankBroken,
                    key.clone(),
                ));
            }
        }
        let mut check = check_document_equalities(EqualityCheck {
            verify_supplied_rows: matches!(hints, RowHints::Checker(_))
                && dispatch == ProfileDispatch::Exact
                && !document.cyclic_dtmc
                && bound_side.is_none(),
            graph: &graph,
            values: &values,
            objective,
            bound: &bound,
            relation,
            named: subset.as_ref(),
            reward: reward.as_ref(),
            limits,
            cancel,
            meter,
            control,
        })?;
        if document.cyclic_dtmc && event.is_some() {
            let claim_bound = match &claim.form() {
                ProbForm::Reach { bound, .. } => bound,
                _ => return Err(ProbabilityDocumentError::Unsupported),
            };
            check =
                super::cyclic_state::claim_acceptance(check, claim_bound, limits, cancel, meter)?;
        }
        if let ExactProbabilityCertificateCheck::Accepted(accepted) = &mut check {
            accepted.document = Some(bytes.into());
        }
        poll(cancel)?;
        Ok(check)
    })
}

fn malformed_ranking() -> ExactProbabilityCertificateCheck {
    ExactProbabilityCertificateCheck::Rejected(ProbabilityCertificateRejection {
        rule: ProbabilityCertificateRule::Malformed,
        at: ProbabilityCertificateLocus::Member("ranking"),
    })
}

#[implements("FR-201-AC-36", "FR-201-AC-91")]
fn reward_rank_progress(
    state: &CheckerState,
    rank: u64,
    ranks: &BTreeMap<ProbabilityProductKey, u64>,
    named: Option<&BTreeSet<ProbabilityProductKey>>,
    infinite: Option<&BTreeSet<ProbabilityProductKey>>,
    meter: &ProbabilityCheck<'_>,
    cancel: &Cancel,
) -> Result<bool, ProbabilityDocumentError> {
    if state.terminal == Some(true) {
        return Ok(rank == 0);
    }
    let mut progress = false;
    for edge in state.choices.iter().flatten() {
        super::reward::visit(cancel, meter)?;
        // A partial lower may progress through an omitted state; an exact
        // finite row must progress within the independently finite region.
        let omitted = named.is_some_and(|named| !named.contains(&edge.target));
        let finite = infinite.is_none_or(|infinite| !infinite.contains(&edge.target));
        if positive(&edge.probability)
            && finite
            && (omitted || ranks.get(&edge.target).is_some_and(|next| *next < rank))
        {
            progress = true;
            break;
        }
    }
    Ok(rank > 0 && progress)
}

pub(super) fn document_admission_error(
    error: ProbabilityDocumentError,
) -> Result<ExactProbabilityCertificateCheck, ProbabilityDocumentError> {
    match error {
        ProbabilityDocumentError::MissingMember("ranking") => Ok(malformed_ranking()),
        ProbabilityDocumentError::MalformedMember(member) => Ok(
            ExactProbabilityCertificateCheck::Rejected(ProbabilityCertificateRejection {
                rule: ProbabilityCertificateRule::Malformed,
                at: ProbabilityCertificateLocus::Member(member),
            }),
        ),
        ProbabilityDocumentError::MissingMember("components") => Ok(
            ExactProbabilityCertificateCheck::Rejected(ProbabilityCertificateRejection {
                rule: ProbabilityCertificateRule::Malformed,
                at: ProbabilityCertificateLocus::Member("components"),
            }),
        ),
        other => Err(other),
    }
}

pub(super) fn check_scalar(
    value: &Rational,
    limits: ProbabilityDocumentLimits,
) -> Result<(), ProbabilityDocumentError> {
    if value.numerator().magnitude_bits() > limits.scalar_bits
        || value.denominator().magnitude_bits() > limits.scalar_bits
    {
        Err(exceeded(
            ProbabilityDocumentLimit::RationalBits,
            limits.scalar_bits,
            value
                .numerator()
                .magnitude_bits()
                .max(value.denominator().magnitude_bits()),
        ))
    } else {
        Ok(())
    }
}

#[allow(clippy::too_many_arguments)]
fn action_sum(
    key: &ProbabilityProductKey,
    choice_index: usize,
    choice: &ProbabilityChoice,
    values: &BTreeMap<ProbabilityProductKey, Rational>,
    reward: Option<&super::reward::RewardGraph>,
    limits: ProbabilityDocumentLimits,
    cancel: &Cancel,
    meter: &ProbabilityCheck<'_>,
    control: &super::reward::RewardControl<'_>,
) -> Result<Rational, ProbabilityDocumentError> {
    let mut sum = meter.integer(0)?;
    let mut mass = meter.integer(0)?;
    for (edge_index, edge) in choice.iter().enumerate() {
        control.phase(super::reward::RewardProbabilityPhase::Arithmetic)?;
        if negative(&edge.probability) {
            return Err(ProbabilityDocumentError::Malformed);
        }
        check_scalar(&edge.probability, limits)?;
        let next = values
            .get(&edge.target)
            .ok_or(ProbabilityDocumentError::Malformed)?;
        let next = if let Some(reward) = reward {
            let cost = reward
                .costs
                .get(key)
                .and_then(|choices| choices.get(choice_index))
                .and_then(|costs| costs.get(edge_index))
                .ok_or(ProbabilityDocumentError::Malformed)?;
            check_scalar(cost, limits)?;
            arithmetic(
                filament_exact::RationalArithmetic::Add(cost, next),
                meter,
                cancel,
            )?
        } else {
            meter.copy(next)?
        };
        check_scalar(&next, limits)?;
        let product = arithmetic(
            filament_exact::RationalArithmetic::Multiply(&edge.probability, &next),
            meter,
            cancel,
        )?;
        check_scalar(&product, limits)?;
        mass = arithmetic(
            filament_exact::RationalArithmetic::Add(&mass, &edge.probability),
            meter,
            cancel,
        )?;
        sum = arithmetic(
            filament_exact::RationalArithmetic::Add(&sum, &product),
            meter,
            cancel,
        )?;
        check_scalar(&mass, limits)?;
        check_scalar(&sum, limits)?;
    }
    if mass != meter.integer(1)? {
        return Err(ProbabilityDocumentError::Malformed);
    }
    Ok(sum)
}

#[allow(clippy::too_many_arguments)]
#[implements("FSpec-FR-412-AC-45", "FR-203-AC-24")]
#[implements("FR-201-AC-36", "FR-201-AC-37", "FR-201-AC-38", "FR-201-AC-91")]
#[implements("FR-203-AC-24")]
fn check_dtmc_expected_reward_exact(
    graph: &CheckerGraph,
    objective: ProbabilityObjective,
    bound: &Bound,
    reward: &super::reward::RewardGraph,
    finite_rows: &[ExactProbabilityValue],
    infinity_rows: &[ProbabilityProductKey],
    ranks: &BTreeMap<ProbabilityProductKey, u64>,
    bytes: &[u8],
    limits: ProbabilityDocumentLimits,
    cancel: &Cancel,
    meter: &ProbabilityCheck<'_>,
    control: &super::reward::RewardControl<'_>,
) -> Result<ExactProbabilityCertificateCheck, ProbabilityDocumentError> {
    if ranks.len() != graph.states.len() || ranks.keys().any(|key| !graph.states.contains_key(key))
    {
        return Ok(malformed_ranking());
    }
    let keys = graph.states.keys().cloned().collect::<Vec<_>>();
    let indices = keys
        .iter()
        .enumerate()
        .map(|(index, key)| (key.clone(), index))
        .collect::<BTreeMap<_, _>>();
    let mut edges = vec![Vec::new(); keys.len()];
    let mut reverse = vec![Vec::new(); keys.len()];
    let mut positive_reward_in_closed_states = vec![false; keys.len()];
    for (source, key) in keys.iter().enumerate() {
        super::reward::visit(cancel, meter)?;
        let state = graph
            .states
            .get(key)
            .ok_or(ProbabilityDocumentError::Malformed)?;
        if state.choices.len() > 1 {
            return Err(ProbabilityDocumentError::Unsupported);
        }
        if let Some(choice) = state.choices.first() {
            for (edge_index, edge) in choice.iter().enumerate() {
                super::reward::visit(cancel, meter)?;
                if !positive(&edge.probability) {
                    continue;
                }
                let target = *indices
                    .get(&edge.target)
                    .ok_or(ProbabilityDocumentError::Malformed)?;
                edges[source].push(target);
                reverse[target].push(source);
                let cost = reward
                    .costs
                    .get(key)
                    .and_then(|choices| choices.first())
                    .and_then(|costs| costs.get(edge_index))
                    .ok_or(ProbabilityDocumentError::Malformed)?;
                positive_reward_in_closed_states[source] |= positive(cost);
            }
        }
    }
    let mut tick = |_| super::reward::visit(cancel, meter);
    let (_, components, closed) = bottom_components(&edges, &reverse, &mut tick)?;
    let mut infinite = BTreeSet::new();
    for (component_index, component) in components.iter().enumerate() {
        if closed[component_index]
            && component
                .iter()
                .any(|state| positive_reward_in_closed_states[*state])
        {
            for state in component {
                if graph
                    .states
                    .get(&keys[*state])
                    .is_some_and(|state| state.terminal != Some(true))
                {
                    infinite.insert(keys[*state].clone());
                }
            }
        }
    }
    let mut pending = infinite.iter().cloned().collect::<VecDeque<_>>();
    while let Some(target) = pending.pop_front() {
        super::reward::visit(cancel, meter)?;
        let target_index = *indices
            .get(&target)
            .ok_or(ProbabilityDocumentError::Malformed)?;
        for predecessor in &reverse[target_index] {
            let key = keys[*predecessor].clone();
            if graph
                .states
                .get(&key)
                .is_some_and(|state| state.terminal != Some(true))
                && infinite.insert(key.clone())
            {
                pending.push_back(key);
            }
        }
    }
    let markers = infinity_rows.iter().cloned().collect::<BTreeSet<_>>();
    let mut values = BTreeMap::new();
    for row in finite_rows {
        super::reward::visit(cancel, meter)?;
        let graph_contains = graph.states.contains_key(&row.state);
        let negative = negative(&row.value);
        let duplicate = values.contains_key(&row.state);
        if !graph_contains || negative || duplicate {
            return Err(ProbabilityDocumentError::MalformedMember("values"));
        }
        values.insert(row.state.clone(), meter.copy(&row.value)?);
        check_scalar(&row.value, limits)?;
    }
    for key in &keys {
        super::reward::visit(cancel, meter)?;
        if infinite.contains(key) != markers.contains(key) {
            return Ok(rejected(
                ProbabilityCertificateRule::InequalityFails,
                key.clone(),
            ));
        }
        if !infinite.contains(key) && !values.contains_key(key) {
            return Err(ProbabilityDocumentError::MalformedMember("values"));
        }
    }
    if markers.iter().any(|key| !graph.states.contains_key(key))
        || values.len().saturating_add(markers.len()) != graph.states.len()
    {
        return Err(ProbabilityDocumentError::MalformedMember("values"));
    }

    for (key, state) in &graph.states {
        control.phase(super::reward::RewardProbabilityPhase::Ranks)?;
        super::reward::visit(cancel, meter)?;
        let rank = ranks.get(key).ok_or(ProbabilityDocumentError::Malformed)?;
        if infinite.contains(key) {
            continue;
        }
        control.phase(super::reward::RewardProbabilityPhase::Progress)?;
        super::reward::visit(cancel, meter)?;
        if !reward_rank_progress(state, *rank, ranks, None, Some(&infinite), meter, cancel)? {
            return Ok(rejected(
                ProbabilityCertificateRule::RankBroken,
                key.clone(),
            ));
        }
    }

    for (key, state) in &graph.states {
        control.phase(super::reward::RewardProbabilityPhase::Arithmetic)?;
        super::reward::visit(cancel, meter)?;
        if infinite.contains(key) {
            continue;
        }
        let offered = values.get(key).ok_or(ProbabilityDocumentError::Malformed)?;
        let expected = if state.terminal == Some(true) {
            meter.integer(0)?
        } else {
            let choice = state
                .choices
                .first()
                .ok_or(ProbabilityDocumentError::Malformed)?;
            let costs = reward
                .costs
                .get(key)
                .and_then(|choices| choices.first())
                .map(Vec::as_slice);
            let Some(value) = super::reward::exact_dtmc_action_value(
                choice, costs, &values, &infinite, meter, cancel,
            )?
            else {
                return Ok(rejected(
                    ProbabilityCertificateRule::InequalityFails,
                    key.clone(),
                ));
            };
            value
        };
        if offered != &expected {
            return Ok(rejected(
                ProbabilityCertificateRule::InequalityFails,
                key.clone(),
            ));
        }
    }
    let mut selected_root: Option<(ProbabilityProductKey, bool, Rational)> = None;
    for root in &graph.initial_states {
        let value = match values.get(root) {
            Some(value) => meter.copy(value)?,
            None => meter.integer(0)?,
        };
        let is_infinite = infinite.contains(root);
        selected_root = Some(match selected_root {
            None => (root.clone(), is_infinite, value),
            Some((previous_root, previous_infinite, previous)) => {
                // A plain workload takes the end its bound reads (FR-203-AC-24).
                let least = match objective {
                    ProbabilityObjective::Minimum | ProbabilityObjective::WorkloadMinimum => true,
                    ProbabilityObjective::Maximum | ProbabilityObjective::WorkloadMaximum => false,
                    ProbabilityObjective::Workload => matches!(bound, Bound::AtLeast(_)),
                };
                let take = if least {
                    (!is_infinite && previous_infinite)
                        || (is_infinite == previous_infinite && meter.lt(&value, &previous)?)
                } else {
                    (is_infinite && !previous_infinite)
                        || (is_infinite == previous_infinite && meter.gt(&value, &previous)?)
                };
                if take {
                    (root.clone(), is_infinite, value)
                } else {
                    (previous_root, previous_infinite, previous)
                }
            }
        });
    }
    let (root, is_infinite, value) = selected_root.ok_or(ProbabilityDocumentError::Malformed)?;
    let meets = if is_infinite {
        matches!(bound, Bound::AtLeast(_))
    } else {
        match bound {
            Bound::AtLeast(threshold) => meter.ge(&value, threshold)?,
            Bound::AtMost(threshold) => meter.le(&value, threshold)?,
        }
    };
    if !meets {
        return Ok(rejected(ProbabilityCertificateRule::ThresholdMissed, root));
    }
    if is_infinite {
        return Ok(ExactProbabilityCertificateCheck::AcceptedInfinite(
            ProbabilityValueFreeAcceptance {
                document: bytes.into(),
                side: match bound {
                    Bound::AtLeast(_) => ProbabilityBoundSide::AtLeast,
                    Bound::AtMost(_) => ProbabilityBoundSide::AtMost,
                },
            },
        ));
    }
    let mut check = check_threshold_at(&root, &values, bound, true, limits, cancel, meter)?;
    if let ExactProbabilityCertificateCheck::Accepted(accepted) = &mut check {
        accepted.document = Some(bytes.into());
    }
    Ok(check)
}

struct EqualityCheck<'a, 'control, 'c> {
    verify_supplied_rows: bool,
    graph: &'a CheckerGraph,
    values: &'a BTreeMap<ProbabilityProductKey, Rational>,
    objective: ProbabilityObjective,
    bound: &'a Bound,
    relation: ValueRelation,
    named: Option<&'a BTreeSet<ProbabilityProductKey>>,
    reward: Option<&'a super::reward::RewardGraph>,
    limits: ProbabilityDocumentLimits,
    cancel: &'a Cancel,
    meter: &'a ProbabilityCheck<'c>,
    control: &'a super::reward::RewardControl<'control>,
}

impl EqualityCheck<'_, '_, '_> {
    #[implements("FR-201-AC-11")]
    fn exact_action_holds(
        &self,
        key: &ProbabilityProductKey,
        choice: &ProbabilityChoice,
        value: &Rational,
    ) -> Result<bool, ProbabilityDocumentError> {
        let meter = self.meter;
        meter.visit_edges(choice.len())?;
        // The verifier checks mass before products. Only reorder when all
        // ordered scalar operations on the weighted values provably fit.
        // On a miss the original loop owns the first diagnostic and visits
        // have already been charged once. Never retry a verifier stop.
        let ordered = || {
            #[cfg(feature = "test-support")]
            ExactRowCounts::observe(|counts| {
                counts.ordered_fallbacks += 1;
                counts.ordinary += 1;
            });
            action_sum(
                key,
                0,
                choice,
                self.values,
                None,
                self.limits,
                self.cancel,
                meter,
                self.control,
            )
            .map(|sum| &sum == value)
        };
        let mut inline = [(value, value); 4];
        let Some(terms) = inline.get_mut(..choice.len()) else {
            return ordered();
        };
        let width = |q: &Rational| {
            q.numerator()
                .magnitude_bits()
                .max(q.denominator().magnitude_bits())
        };
        let cap = meter
            .bounds()
            .limits()
            .integer_bits
            .min(self.limits.scalar_bits);
        let mut bits = 0_u64;
        for (term, edge) in terms.iter_mut().zip(choice) {
            meter.poll()?;
            let Some(next) = self.values.get(&edge.target) else {
                return ordered();
            };
            // Multiplication adds factor widths, cross-multiplication
            // adds the previous width and the sum needs one carry bit.
            let Some(next_bits) = bits
                .checked_add(width(&edge.probability))
                .and_then(|n| n.checked_add(width(next)))
                .and_then(|n| n.checked_add(1))
            else {
                return ordered();
            };
            if next_bits > cap || negative(&edge.probability) {
                return ordered();
            }
            bits = next_bits;
            *term = (&edge.probability, next);
        }
        let mut mass = meter.integer(0)?;
        for &(probability, _) in terms.iter() {
            self.control
                .phase(super::reward::RewardProbabilityPhase::Arithmetic)?;
            mass = arithmetic(
                filament_exact::RationalArithmetic::Add(&mass, probability),
                meter,
                self.cancel,
            )?;
            check_scalar(&mass, self.limits)?;
        }
        if mass != meter.integer(1)? {
            return Err(ProbabilityDocumentError::Malformed);
        }
        poll(self.cancel)?;
        let verified = meter.finish(filament_exact::verify_rational_sum_of_products(
            terms,
            value,
            meter.bounds(),
            meter.storage(),
        ))?;
        #[cfg(feature = "test-support")]
        if verified {
            ExactRowCounts::observe(|counts| counts.verified += 1);
        }
        Ok(verified)
    }
}

fn check_document_equalities(
    input: EqualityCheck<'_, '_, '_>,
) -> Result<ExactProbabilityCertificateCheck, ProbabilityDocumentError> {
    let EqualityCheck {
        verify_supplied_rows,
        graph,
        values,
        objective,
        bound,
        relation,
        named,
        reward,
        limits,
        cancel,
        meter,
        control,
    } = input;
    for (key, state) in &graph.states {
        super::reward::visit(cancel, meter)?;
        if named.is_some_and(|keys| !keys.contains(key)) {
            continue;
        }
        let value = values.get(key).ok_or(ProbabilityDocumentError::Malformed)?;
        // Exact admits each product and prefix under the check's scalar cap.
        // Keep the separate document checks when its cap is stricter.
        if verify_supplied_rows
            && state.terminal.is_none()
            && reward.is_none()
            && relation == ValueRelation::Exact
            && meter.bounds().limits().integer_bits <= limits.scalar_bits
        {
            if let [choice] = state.choices.as_slice() {
                if !input.exact_action_holds(key, choice, value)? {
                    return Ok(rejected(
                        ProbabilityCertificateRule::InequalityFails,
                        key.clone(),
                    ));
                }
                continue;
            }
        }
        let expected = match state.terminal {
            Some(true) => meter.integer(i64::from(reward.is_none()))?,
            Some(false) => meter.integer(0)?,
            None => {
                #[cfg(feature = "test-support")]
                ExactRowCounts::observe(|counts| counts.ordinary += 1);
                if state.choices.is_empty()
                    || objective == ProbabilityObjective::Workload && state.choices.len() != 1
                {
                    return Err(ProbabilityDocumentError::Unsupported);
                }
                let mut expected: Option<Rational> = None;
                for (choice_index, choice) in state.choices.iter().enumerate() {
                    meter.visit_edges(choice.len())?;
                    let sum = action_sum(
                        key,
                        choice_index,
                        choice,
                        values,
                        reward,
                        limits,
                        cancel,
                        meter,
                        control,
                    )?;
                    expected = Some(match expected {
                        None => sum,
                        Some(previous) => match objective {
                            ProbabilityObjective::Minimum => meter.min(&previous, &sum)?,
                            ProbabilityObjective::Maximum => meter.max(&previous, &sum)?,
                            ProbabilityObjective::Workload
                            | ProbabilityObjective::WorkloadMinimum
                            | ProbabilityObjective::WorkloadMaximum => {
                                return Err(ProbabilityDocumentError::Unsupported);
                            }
                        },
                    });
                }
                expected.ok_or(ProbabilityDocumentError::Malformed)?
            }
        };
        let state_relation = if state.terminal.is_some() {
            ValueRelation::Exact
        } else {
            relation
        };
        if !state_relation.holds(value, &expected, &GraphWork::unmetered(meter))? {
            return Ok(rejected(
                ProbabilityCertificateRule::InequalityFails,
                key.clone(),
            ));
        }
    }
    check_threshold(
        graph,
        values,
        bound,
        relation.tests_threshold(),
        limits,
        cancel,
        meter,
    )
}

#[implements("FR-1042-AC-36", "FR-203-AC-23", "FR-203-AC-24")]
fn check_threshold(
    graph: &CheckerGraph,
    values: &BTreeMap<ProbabilityProductKey, Rational>,
    bound: &Bound,
    check_bound: bool,
    limits: ProbabilityDocumentLimits,
    cancel: &Cancel,
    meter: &ProbabilityCheck<'_>,
) -> Result<ExactProbabilityCertificateCheck, ProbabilityDocumentError> {
    let root = super::initial_roots::least_favourable(graph, values, bound, meter)?;
    check_threshold_at(root, values, bound, check_bound, limits, cancel, meter)
}

pub(super) fn check_threshold_at(
    initial_key: &ProbabilityProductKey,
    values: &BTreeMap<ProbabilityProductKey, Rational>,
    bound: &Bound,
    check_bound: bool,
    limits: ProbabilityDocumentLimits,
    cancel: &Cancel,
    meter: &ProbabilityCheck<'_>,
) -> Result<ExactProbabilityCertificateCheck, ProbabilityDocumentError> {
    let initial = values
        .get(initial_key)
        .ok_or(ProbabilityDocumentError::Malformed)?;
    let threshold = match bound {
        Bound::AtLeast(value) | Bound::AtMost(value) => value,
    };
    check_scalar(threshold, limits)?;
    let meets = !check_bound
        || match bound {
            Bound::AtLeast(threshold) => meter.ge(initial, threshold)?,
            Bound::AtMost(threshold) => meter.le(initial, threshold)?,
        };
    if !meets {
        return Ok(rejected(
            ProbabilityCertificateRule::ThresholdMissed,
            initial_key.clone(),
        ));
    }
    poll(cancel)?;
    let mut rows = Vec::new();
    crate::certificate::exact_ops::growth(&mut rows, values.len(), meter)
        .map_err(|stop| meter.stop_error(stop))?;
    for (state, value) in values {
        rows.push(ExactProbabilityValue {
            state: state.clone(),
            value: meter.copy(value)?,
        });
    }
    Ok(ExactProbabilityCertificateCheck::Accepted(Box::new(
        ExactProbabilityAcceptance {
            initial_values: None,
            bound: None,
            policy: Vec::new(),
            certificate: ExactProbabilityCertificate { values: rows },
            document: None,
            value: meter.copy(initial)?,
            side: match bound {
                Bound::AtLeast(_) => ProbabilityBoundSide::AtLeast,
                Bound::AtMost(_) => ProbabilityBoundSide::AtMost,
            },
        },
    )))
}

pub(super) fn arithmetic(
    operation: filament_exact::RationalArithmetic<'_>,
    meter: &ProbabilityCheck<'_>,
    cancel: &Cancel,
) -> Result<Rational, ProbabilityDocumentError> {
    poll(cancel)?;
    meter.finish(meter.arithmetic(operation))
}

// Admission is shared by the source facade, before compilation or enumeration.
#[implements("FR-921-AC-33")]
pub(super) fn certificate_identity(
    bytes: &[u8],
    limits: ProbabilityDocumentLimits,
    cancel: &Cancel,
) -> Result<ObligationIdentity, ProbabilityDocumentError> {
    // A proof-role bound document names its claim by its base document's identity.
    let unwrapped = value_bounds::unwrap(bytes, limits, cancel)?;
    let bytes = unwrapped
        .as_ref()
        .map_or(bytes, |bound| bound.exact.as_slice());
    if profile_dispatch(bytes, limits, cancel)? == ProfileDispatch::Measure {
        return measure::identity(bytes, limits, cancel);
    }
    if profile_dispatch(bytes, limits, cancel)? == ProfileDispatch::OnEach {
        return instances::identity(bytes, limits, cancel);
    }
    if profile_dispatch(bytes, limits, cancel)? == ProfileDispatch::OnEachWindow {
        return instances::timed_window_identity(bytes, limits, cancel);
    }
    if profile_dispatch(bytes, limits, cancel)? == ProfileDispatch::LongRun {
        return long_run::certificate_identity(bytes, limits, cancel);
    }
    if profile_dispatch(bytes, limits, cancel)? == ProfileDispatch::ResetLongRun {
        return Ok(reset_long_run::read_reset_long_run_probability_certificate(
            bytes, limits, cancel,
        )?
        .certificate
        .identity);
    }
    if profile_dispatch(bytes, limits, cancel)? == ProfileDispatch::GeneralLongRun {
        let own_bounds = ProbabilityBounds::new(&limits, cancel);
        let own_check = ProbabilityCheck::start(&own_bounds);
        let meter = &own_check;
        let mut storage = 0;
        return general_long_run::identity_with_budget(bytes, limits, cancel, meter, &mut storage);
    }
    Ok(read_probability_proof_document(bytes, limits, cancel)?
        .document()
        .identity
        .clone())
}

#[cfg(test)]
mod tests {
    use super::*;
    use fsl_replay_base::test_support::prelude::*;
    use ix_trace_rs::trace;

    #[trace("TC-636", "TC-1165", "FR-282-AC-21")]
    #[test]
    fn cancellation_at_a_certificate_reader_charge_stops_parsing() {
        use filament_exact::CancelCause;

        let control = Cancel::new();
        let document = document();
        let bytes = write_probability_certificate(&document, limits(), &control).unwrap();
        assert_eq!(
            read_probability_certificate(&bytes, limits(), &control).unwrap(),
            document
        );

        for cause in [CancelCause::Requested, CancelCause::Deadline] {
            let cancel = Cancel::new();
            let mut charged = 0;
            let result = read_canonical_certificate(&bytes, limits(), &cancel, |total| {
                assert!(total > 0);
                charged = total;
                cancel.cancel(cause);
            });
            assert!(charged > 0, "a real reader allocation was admitted");
            assert!(
                matches!(result, Err(ProbabilityDocumentError::Cancelled(found)) if found == cause)
            );
        }
    }

    #[trace("TC-636", "FR-201-AC-25", "FR-282-AC-19")]
    #[test]
    fn cyclic_profile_roundtrip_retains_its_explicit_selection() {
        let cancel = Cancel::new();
        let mut cyclic = document();
        cyclic.cyclic_dtmc = true;
        let bytes = write_probability_certificate(&cyclic, limits(), &cancel).unwrap();
        let decoded = read_probability_certificate(&bytes, limits(), &cancel).unwrap();
        assert_eq!(decoded, cyclic);
        assert_eq!(
            write_probability_certificate(&decoded, limits(), &cancel).unwrap(),
            bytes
        );
        let old = document();
        let old_bytes = write_probability_certificate(&old, limits(), &cancel).unwrap();
        assert_ne!(old_bytes, bytes);
        assert!(
            !read_probability_certificate(&old_bytes, limits(), &cancel)
                .unwrap()
                .cyclic_dtmc
        );
    }

    #[trace("TC-636", "FR-201-AC-21", "FR-201-AC-22")]
    #[test]
    fn reward_codec_preserves_large_values_and_closed_objective_without_changing_probability_codec()
    {
        let cancel = Cancel::new();
        let original = document();
        let probability = write_probability_certificate(&original, limits(), &cancel).unwrap();
        let mut reward = document();
        reward.reward = Some(ProbabilityRewardObjective {
            model: reward.identity.node().clone(),
            name: fsl_replay_base::test_support::fixture_identifier("cost"),
            unit: None,
        });
        reward.values[0].value = rational(4);
        let bytes = write_probability_certificate(&reward, limits(), &cancel).unwrap();
        let read = read_probability_certificate(&bytes, limits(), &cancel).unwrap();
        assert_eq!(read, reward);
        assert_eq!(
            write_probability_certificate(&read, limits(), &cancel).unwrap(),
            bytes
        );
        let mut wire: Value = serde_json::from_slice(&bytes).unwrap();
        assert_eq!(wire["objective"]["profile"], REWARD_PROFILE);
        assert_eq!(wire["objective"].as_object().unwrap().len(), 6);
        wire["objective"]["event"] = json!("until");
        let mixed = serde_json::to_vec(&wire).unwrap();
        assert!(matches!(
            read_probability_certificate(&mixed, limits(), &cancel),
            Err(ProbabilityDocumentError::Malformed)
        ));
        wire["objective"].as_object_mut().unwrap().remove("event");
        wire["objective"].as_object_mut().unwrap().remove("unit");
        let missing = serde_json::to_vec(&wire).unwrap();
        assert!(matches!(
            read_probability_certificate(&missing, limits(), &cancel),
            Err(ProbabilityDocumentError::Malformed)
        ));
        assert_eq!(
            write_probability_certificate(&original, limits(), &cancel).unwrap(),
            probability
        );
    }

    pub(super) fn limits() -> ProbabilityDocumentLimits {
        ProbabilityDocumentLimits {
            bytes: 1_000_000,
            storage_bytes: 8_000_000,
            states: 100,
            edges: 100,
            scalar_bits: 128,
            state_edge_visits: 10_000_000,
        }
    }

    pub(super) fn assert_backend_provider_schema(bytes: &[u8]) {
        let provider_schema: Value = serde_json::from_slice(
            filament_specification::published_file("proposals/backend-provider-v1/schema.json")
                .expect("the published backend-provider schema exists"),
        )
        .expect("the published provider schema is JSON");
        let checked_package_schema: Value = serde_json::from_slice(
            filament_specification::published_file("proposals/checked-package-v2/schema.json")
                .expect("the published checked-package schema exists"),
        )
        .expect("the published package schema is JSON");
        let mut options = jsonschema::JSONSchema::options();
        options
            .with_draft(jsonschema::Draft::Draft202012)
            .with_document(
                "urn:filament:backend-provider:v1".to_owned(),
                provider_schema,
            )
            .with_document(
                "urn:filament:checked-package:v2".to_owned(),
                checked_package_schema,
            );
        let schema = options
            .compile(&json!({
                "$ref": "urn:filament:backend-provider:v1#/$defs/ProbabilityCertificate"
            }))
            .expect("the published backend-provider schema compiles");
        let wire: Value = serde_json::from_slice(bytes).expect("the certificate is JSON");
        if let Err(errors) = schema.validate(&wire) {
            let errors = errors
                .map(|error| {
                    format!(
                        "{} at {}: {}",
                        error.schema_path, error.instance_path, error
                    )
                })
                .collect::<Vec<_>>();
            panic!("certificate violates the published provider schema: {errors:?}");
        };
    }

    #[trace("TC-636", "FR-201-AC-21", "FR-201-AC-22")]
    #[test]
    fn reward_unit_descriptors_use_bounded_input_depth_parsing() {
        let cancel = Cancel::new();
        let mut reward = document();
        let mut node = reward.identity.node().clone();
        for _ in 0..256 {
            node = filament_exact::NodeKey::construct(
                "unit".to_owned(),
                vec![filament_exact::PathSegment::Node(node)],
                0,
                fsl_replay_base::test_support::fixture_bounds(),
                fsl_replay_base::test_support::fixture_storage(),
            )
            .unwrap();
        }
        for unit in [
            filament_exact::UnitId::Declared(node.clone()),
            filament_exact::UnitId::from_compound_terms(
                vec![(node, fixture_integer_value(-1))],
                fsl_replay_base::test_support::fixture_bounds(),
                fsl_replay_base::test_support::fixture_storage(),
            )
            .unwrap(),
            filament_exact::UnitId::from_compound_terms(
                Vec::new(),
                fsl_replay_base::test_support::fixture_bounds(),
                fsl_replay_base::test_support::fixture_storage(),
            )
            .unwrap(),
        ] {
            reward.reward = Some(ProbabilityRewardObjective {
                model: reward.identity.node().clone(),
                name: fsl_replay_base::test_support::fixture_identifier("cost"),
                unit: Some(unit),
            });
            let bytes = write_probability_certificate(&reward, limits(), &cancel).unwrap();
            assert_eq!(
                read_probability_certificate(&bytes, limits(), &cancel).unwrap(),
                reward
            );
        }
    }

    pub(super) fn document() -> ProbabilityCertificateDocument {
        let key = fixture_key(0);
        ProbabilityCertificateDocument {
            cyclic_dtmc: false,
            reward: None,
            identity: ObligationIdentity::new(crate::fixture_node(1), None, 0),
            targets: vec![key.clone()],
            event: None,
            failures: Vec::new(),
            optimization: ProbabilityObjective::Minimum,
            timed: None,
            values: vec![ExactProbabilityValue {
                state: key.clone(),
                value: rational(1),
            }],
            ranking: vec![(key, 0)],
            policy: None,
        }
    }

    /// FR-921-AC-21: nonempty targets do not select the value-free wire kind.
    #[trace("FR-921-AC-21")]
    #[test]
    fn elapsed_vacuous_kind_requires_empty_targets() {
        let mut original = document();
        original.values.clear();
        original.ranking.clear();
        original.timed = Some(TimedProbabilityObjective {
            route: TimedProbabilityRoute::Digital,
            unit: crate::fixture_node(2),
            scale: 1,
            form: TimedProbabilityForm::ElapsedQuantile,
            chain: None,
        });
        let bytes = writer::encode_profile(&original, limits(), &Cancel::new(), false)
            .expect("encodes the nonempty-target document without vacuity");
        let wire: Value = serde_json::from_slice(&bytes).expect("wire document");
        assert_eq!(wire["kind"], "exact");
        assert!(wire.get("conditional").is_none());
        assert!(!wire["objective"]["targets"].as_array().unwrap().is_empty());
        assert!(wire["values"].as_array().unwrap().is_empty());
        assert!(wire["ranking"].as_array().unwrap().is_empty());
    }

    pub(super) fn model_bytes(index: usize) -> &'static [u8] {
        match index {
            0 => include_bytes!(
                "../../../tools/fsl-probability-check/tests/fixtures/link.model-key-0.json"
            ),
            1 => include_bytes!(
                "../../../tools/fsl-probability-check/tests/fixtures/link.model-key-1.json"
            ),
            _ => panic!("two production model-state vectors"),
        }
    }
    pub(super) fn fixture_key(index: usize) -> ProbabilityProductKey {
        model_state_product_key(None, model_bytes(index)).unwrap()
    }

    #[trace("FR-196-AC-9", "FR-196-AC-18", "FR-259-AC-7")]
    #[test]
    fn key_transport_preserves_legacy_and_rooted_parts_before_admission() {
        let legacy = fixture_key(0);
        let text = URL_SAFE_NO_PAD.encode(legacy.as_bytes());
        assert_eq!(
            read_key_transport(&text, limits())
                .unwrap()
                .parts()
                .as_slice()
                .len(),
            8
        );
        assert_eq!(decode_key(&text, limits()).unwrap(), legacy);
        let exact = legacy.as_bytes().len() as u64;
        assert_eq!(
            decode_key(
                &text,
                ProbabilityDocumentLimits {
                    bytes: exact,
                    ..limits()
                }
            )
            .unwrap(),
            legacy
        );
        assert!(matches!(decode_key(
                &text,
                ProbabilityDocumentLimits {
                    bytes: exact - 1,
                    ..limits()
                }
            ), Err(ProbabilityDocumentError::Limit { limit, bound, actual }) if (limit, bound, actual) == (ProbabilityDocumentLimit::Bytes, exact - 1, exact)));
        for root in [0, 7] {
            let rooted = key::with_root_index(
                &legacy,
                root,
                ProbabilityDocumentIoLimits {
                    bytes: limits().bytes,
                    storage_bytes: limits().storage_bytes,
                },
                &Cancel::new(),
                &mut 0,
            )
            .unwrap();
            let text = URL_SAFE_NO_PAD.encode(rooted.as_bytes());
            let transport = read_key_transport(&text, limits()).unwrap();
            let parts = transport.parts();
            assert_eq!(parts.as_slice().len(), 9);
            assert!(
                matches!(parts.as_slice()[8].node(), filament_canonical::Node::Number(number) if number.text() == root.to_string())
            );
            assert_eq!(decode_key(&text, limits()).unwrap(), rooted);
        }
        let mut raw: Value = serde_json::from_slice(legacy.as_bytes()).unwrap();
        for invalid in [
            json!("not-an-integer-root"),
            json!(null),
            json!(-1),
            json!(0.5),
        ] {
            raw.as_array_mut().unwrap().truncate(8);
            raw.as_array_mut().unwrap().push(invalid);
            let bytes = canonical(&raw, limits().bytes).unwrap();
            assert!(matches!(
                decode_key(&URL_SAFE_NO_PAD.encode(bytes), limits()),
                Err(ProbabilityDocumentError::Malformed)
            ));
        }
    }

    #[trace("FR-259-AC-8", "FR-259-AC-7")]
    #[test]
    fn key_transport_retains_original_allocation_and_limit_payloads() {
        for requested in [0, 4096] {
            for actual in [
                key_transport_read_error(filament_canonical::ReadError::Allocation { requested }),
                key_transport_write_error(filament_canonical::Error::Allocation { requested }),
            ] {
                let ProbabilityDocumentError::KeyEncoding(
                    fsl_foundation::diagnostic::EncodingRefusal::Allocation { requested: actual },
                ) = actual
                else {
                    panic!("transport must retain the native allocation refusal");
                };
                assert_eq!(actual, requested);
            }
        }
        for (actual, expected_limit, expected_bound, expected_actual) in [
            (
                key_transport_read_error(filament_canonical::ReadError::Limit(
                    filament_canonical::LimitExceeded {
                        kind: filament_canonical::LimitKind::WorkingBytes,
                        bound: 33,
                        required: 34,
                    },
                )),
                ProbabilityDocumentLimit::StorageBytes,
                33,
                34,
            ),
            (
                key_transport_read_error(filament_canonical::ReadError::Limit(
                    filament_canonical::LimitExceeded {
                        kind: filament_canonical::LimitKind::InputBytes,
                        bound: 17,
                        required: 18,
                    },
                )),
                ProbabilityDocumentLimit::Bytes,
                17,
                18,
            ),
            (
                key_transport_write_error(filament_canonical::Error::Limit(
                    filament_canonical::LimitExceeded {
                        kind: filament_canonical::LimitKind::CanonicalBytes,
                        bound: 42,
                        required: 43,
                    },
                )),
                ProbabilityDocumentLimit::Bytes,
                42,
                43,
            ),
        ] {
            let ProbabilityDocumentError::Limit {
                limit,
                bound,
                actual,
            } = actual
            else {
                panic!("transport must retain the complete limit refusal");
            };
            assert_eq!(
                (limit, bound, actual),
                (expected_limit, expected_bound, expected_actual)
            );
        }
    }

    pub(super) fn large_key(size: usize) -> ProbabilityProductKey {
        let mut model: Value = serde_json::from_slice(model_bytes(0)).unwrap();
        // Object identities are caller-provided text; vary that identity in
        // the captured owner's complete typed form, preserving every envelope.
        model["semantic"]["entries"][0]["value"]["entries"][0]["key"]["identity"] =
            json!("m".repeat(size));
        let bytes = canonical(&model, limits().bytes).unwrap();
        model_state_product_key(None, &bytes).unwrap()
    }
    fn bytes() -> Vec<u8> {
        write_probability_certificate(&document(), limits(), &Cancel::new()).unwrap()
    }
    fn mutate(change: impl FnOnce(&mut Value)) -> Vec<u8> {
        let mut value: Value = serde_json::from_slice(&bytes()).unwrap();
        change(&mut value);
        canonical(&value, limits().bytes).unwrap()
    }

    #[trace("FR-201-AC-9")]
    #[test]
    fn exact_probability_typed_rows_never_replace_wire_validation() {
        let cancel = Cancel::new();
        let limits = limits();
        let bounds = ProbabilityBounds::new(&limits, &cancel);
        let typed = document();
        let read = |wire: &[u8], hints| {
            let meter = ProbabilityCheck::start(&bounds);
            read_document_profile_in_role(
                wire, limits, &cancel, &meter, false, None, &mut 0, None, false, hints,
            )
        };
        let altered = mutate(|v| {
            v["values"][0]["value"] = json!({"numerator":"1","denominator":"2"});
        });
        let reducible = mutate(|v| {
            v["values"][0]["value"] = json!({"numerator":"2","denominator":"2"});
        });
        let mut wrong_key = document();
        wrong_key.values[0].state = fixture_key(1);
        for hints in [
            RowHints::None,
            RowHints::Checker(&[]),
            RowHints::Checker(&wrong_key.values),
            RowHints::Checker(&typed.values),
            RowHints::Writer(&typed.values),
        ] {
            assert_eq!(read(&bytes(), hints).unwrap(), typed);
            assert_eq!(
                read(&altered, hints).unwrap().values[0].value,
                fixture_rational(1, 2)
            );
            assert!(matches!(
                read(&reducible, hints),
                Err(ProbabilityDocumentError::Malformed)
            ));
        }
    }

    #[trace("FR-201-AC-9")]
    #[test]
    fn exact_probability_certificate_round_trips() {
        let mut original = document();
        original.identity = ObligationIdentity::new(
            crate::fixture_node(1),
            Some(crate::ModelIdentity::new("model".to_owned())),
            0,
        );
        let bytes = write_probability_certificate(&original, limits(), &Cancel::new()).unwrap();
        assert_backend_provider_schema(&bytes);
        let read = read_probability_certificate(&bytes, limits(), &Cancel::new()).unwrap();
        assert_eq!(read, original);
        assert_eq!(
            write_probability_certificate(&read, limits(), &Cancel::new()).unwrap(),
            bytes
        );
    }

    fn chain_document() -> ProbabilityCertificateDocument {
        let ratio = |numerator: i64, denominator: i64| fixture_rational(numerator, denominator);
        let mut original = document();
        original.timed = Some(TimedProbabilityObjective {
            route: TimedProbabilityRoute::Region,
            unit: crate::fixture_node(2),
            scale: 1,
            form: TimedProbabilityForm::ExpectedElapsed,
            chain: Some(TimedChain {
                initial: 0,
                value: ratio(98, 25),
                states: vec![
                    TimedChainState {
                        state: "00ff".to_owned(),
                        delay: ratio(49, 25),
                        action: "try".to_owned(),
                        branches: vec![
                            TimedChainBranch {
                                target: 0,
                                probability: ratio(1, 2),
                            },
                            TimedChainBranch {
                                target: 1,
                                probability: ratio(1, 2),
                            },
                        ],
                        goal: false,
                    },
                    TimedChainState {
                        state: "0a0b".to_owned(),
                        delay: ratio(0, 1),
                        action: String::new(),
                        branches: Vec::new(),
                        goal: true,
                    },
                ],
            }),
        });
        original
    }

    #[trace("FR-922-AC-6")]
    #[test]
    fn a_refuting_chain_round_trips_through_its_one_wire_type() {
        let original = chain_document();
        let bytes = write_probability_certificate(&original, limits(), &Cancel::new()).unwrap();
        let read = read_probability_certificate(&bytes, limits(), &Cancel::new()).unwrap();
        assert_eq!(read, original);
        assert_eq!(
            write_probability_certificate(&read, limits(), &Cancel::new()).unwrap(),
            bytes
        );
    }

    #[trace("FR-922-AC-7")]
    #[test]
    fn a_chain_with_an_unknown_member_or_a_noncanonical_rational_is_refused() {
        let bytes =
            write_probability_certificate(&chain_document(), limits(), &Cancel::new()).unwrap();
        // The control: the same value, untouched, re-encoded in canonical
        // order, decodes to the original document.
        let untouched: Value = serde_json::from_slice(&bytes).unwrap();
        let control = canonical(&untouched, limits().bytes).unwrap();
        assert_eq!(control, bytes);
        assert_eq!(
            (read_probability_certificate(&control, limits(), &Cancel::new())).unwrap(),
            chain_document()
        );
        let mut value = untouched.clone();
        value["objective"]["timed"]["chain"]["extra"] = json!(1);
        let extra = canonical(&value, limits().bytes).unwrap();
        // The typed chain rejects the member it does not declare.
        assert!(matches!(
            read_probability_certificate(&extra, limits(), &Cancel::new()),
            Err(ProbabilityDocumentError::Malformed)
        ));
        let mut value = untouched;
        value["objective"]["timed"]["chain"]["value"]["numerator"] = json!("098");
        let padded = canonical(&value, limits().bytes).unwrap();
        assert!(matches!(
            read_probability_certificate(&padded, limits(), &Cancel::new()),
            Err(ProbabilityDocumentError::Malformed)
        ));
    }

    #[trace("FR-201-AC-9", "FR-1042-AC-19", "FR-1042-AC-25", "FR-1042-AC-26")]
    #[test]
    fn value_bounds_probability_certificate_round_trips_with_expected_side_policy_and_document() {
        let mut original = document();
        original.identity = ObligationIdentity::new(
            crate::fixture_node(1),
            Some(crate::ModelIdentity::new("model".to_owned())),
            0,
        );
        let cancel = Cancel::new();
        let bytes = write_value_bounds_certificate(
            &original,
            SubsystemBoundKind::Lower,
            crate::BoundMembers {
                ranking: true,
                policy: true,
            },
            limits(),
            &cancel,
        )
        .unwrap();
        assert_backend_provider_schema(&bytes);
        let decoded = read_value_bounds_probability_certificate(&bytes, limits(), &cancel).unwrap();
        assert_eq!(
            decoded,
            ValueBoundsProbabilityCertificate {
                document: original,
                side: SubsystemBoundKind::Lower,
                policy: None,
            }
        );
    }

    #[trace("FR-1042-AC-19", "FR-1042-AC-25", "FR-1042-AC-26")]
    #[test]
    fn value_bounds_probability_certificate_reader_refuses_unknown_and_missing_members_at_wire_locus(
    ) {
        let limits = limits();
        let cancel = Cancel::new();
        let bytes = write_value_bounds_certificate(
            &document(),
            SubsystemBoundKind::Lower,
            crate::BoundMembers {
                ranking: true,
                policy: true,
            },
            limits,
            &cancel,
        )
        .unwrap();
        let mut unknown: Value = serde_json::from_slice(&bytes).unwrap();
        unknown["unexpected"] = json!(true);
        let unknown = canonical(&unknown, limits.bytes).unwrap();
        assert!(
            matches!(read_value_bounds_probability_certificate(&unknown, limits, &cancel), Err(ProbabilityDocumentError::UnknownMember { locus }) if locus.path == vec![ProbabilityDocumentPathSegment::Member("unexpected".into())])
        );

        let mut missing: Value = serde_json::from_slice(&bytes).unwrap();
        missing.as_object_mut().unwrap().remove("objective");
        let missing = canonical(&missing, limits.bytes).unwrap();
        assert!(
            matches!(read_value_bounds_probability_certificate(&missing, limits, &cancel), Err(ProbabilityDocumentError::MissingMemberAt { locus }) if locus.path == vec![ProbabilityDocumentPathSegment::Member("objective".into())])
        );
    }

    #[trace("FR-1042-AC-19", "FR-1042-AC-25", "FR-1042-AC-26")]
    #[test]
    fn value_bounds_policy_hints_round_trip_with_canonical_transition_identity() {
        let limits = limits();
        let cancel = Cancel::new();
        let mut wire: Value = serde_json::from_slice(
            &write_value_bounds_certificate(
                &document(),
                SubsystemBoundKind::Lower,
                crate::BoundMembers {
                    ranking: true,
                    policy: true,
                },
                limits,
                &cancel,
            )
            .unwrap(),
        )
        .unwrap();
        let state = wire["values"][0]["state"].clone();
        let choice = json!({
            "type": "transition",
            "operation": "tick",
            "receiver": null,
            "arguments": []
        });
        wire["policy"] = json!([{"state": state, "choice": choice}]);
        let bytes = canonical(&wire, limits.bytes).unwrap();

        let read = read_value_bounds_probability_certificate(&bytes, limits, &cancel).unwrap();

        assert_eq!(
            read.policy,
            Some(vec![ValueBoundsPolicyHint {
                state: wire["policy"][0]["state"].as_str().unwrap().to_owned(),
                choice: String::from_utf8(
                    canonical(&wire["policy"][0]["choice"], limits.bytes).unwrap(),
                )
                .unwrap(),
            }])
        );
    }

    #[trace("FR-1042-AC-19", "FR-1042-AC-25", "FR-1042-AC-26")]
    #[test]
    fn value_bounds_policy_reader_refuses_invalid_product_key() {
        let limits = limits();
        let cancel = Cancel::new();
        let mut wire: Value = serde_json::from_slice(
            &write_value_bounds_certificate(
                &document(),
                SubsystemBoundKind::Lower,
                crate::BoundMembers {
                    ranking: true,
                    policy: true,
                },
                limits,
                &cancel,
            )
            .unwrap(),
        )
        .unwrap();
        wire["policy"] = json!([{
            "state": "not-a-canonical-product-key",
            "choice": {"type":"transition","operation":"tick","receiver":null,"arguments":[]}
        }]);
        let bytes = canonical(&wire, limits.bytes).unwrap();

        assert!(read_value_bounds_probability_certificate(&bytes, limits, &cancel).is_err());
    }

    #[trace("FR-1042-AC-19", "FR-1042-AC-25", "FR-1042-AC-26")]
    #[test]
    fn value_bounds_policy_reader_refuses_non_transition_choice() {
        let limits = limits();
        let cancel = Cancel::new();
        let mut wire: Value = serde_json::from_slice(
            &write_value_bounds_certificate(
                &document(),
                SubsystemBoundKind::Lower,
                crate::BoundMembers {
                    ranking: true,
                    policy: true,
                },
                limits,
                &cancel,
            )
            .unwrap(),
        )
        .unwrap();
        let state = wire["values"][0]["state"].clone();
        wire["policy"] = json!([{"state": state, "choice": {"type":"not-a-transition"}}]);
        let bytes = canonical(&wire, limits.bytes).unwrap();

        assert!(read_value_bounds_probability_certificate(&bytes, limits, &cancel).is_err());
    }

    #[trace("FR-201-AC-9")]
    #[test]
    fn policy_omitted_document_roundtrips_without_noncanonical_refusal() {
        let original = document();
        let bytes = write_probability_certificate(&original, limits(), &Cancel::new()).unwrap();
        let wire: Value = serde_json::from_slice(&bytes).unwrap();
        assert!(wire.get("policy").is_none());

        let decoded = read_probability_certificate(&bytes, limits(), &Cancel::new()).unwrap();

        assert_eq!(decoded, original);
        assert_eq!(
            write_probability_certificate(&decoded, limits(), &Cancel::new()).unwrap(),
            bytes
        );
    }

    #[trace("FR-201-AC-9")]
    #[test]
    fn structural_identity_nesting_uses_the_shared_iterative_codec() {
        let mut node = crate::fixture_node(1);
        for ordinal in 1..=200 {
            node = filament_exact::NodeKey::construct(
                "fixture".to_owned(),
                vec![filament_exact::PathSegment::Node(node)],
                ordinal,
                fsl_replay_base::test_support::fixture_bounds(),
                fsl_replay_base::test_support::fixture_storage(),
            )
            .unwrap();
        }
        let mut document = document();
        document.identity = ObligationIdentity::new(node, None, 0);
        let bytes = write_probability_certificate(&document, limits(), &Cancel::new()).unwrap();
        assert_eq!(
            read_probability_certificate(&bytes, limits(), &Cancel::new()).unwrap(),
            document
        );
    }

    #[trace("FR-201-AC-11", "FR-282-AC-12")]
    #[test]
    fn storage_and_rational_text_are_admitted_before_rows_or_large_integers() {
        let bytes = bytes();
        let bound = u64::try_from(bytes.len()).unwrap();
        let error = read_probability_certificate(
            &bytes,
            ProbabilityDocumentLimits {
                storage_bytes: bound,
                ..limits()
            },
            &Cancel::new(),
        )
        .unwrap_err();
        let ProbabilityDocumentError::Limit {
            limit,
            bound: actual_bound,
            actual,
        } = error
        else {
            panic!("the bounded canonical reader must refuse its working allocation");
        };
        assert_eq!(limit, ProbabilityDocumentLimit::StorageBytes);
        assert_eq!(actual_bound, bound);
        assert!(actual > bound);
        let text = format!("1{}", "0".repeat(100_000));
        let offered = mutate(|value| {
            value["values"][0]["value"]["numerator"] = json!(text);
        });
        assert!(matches!(
            read_probability_certificate(
                &offered,
                ProbabilityDocumentLimits {
                    scalar_bits: 16,
                    ..limits()
                },
                &Cancel::new()
            ),
            Err(ProbabilityDocumentError::IntegerText {
                bit_bound: 16,
                decimal_digits: 100_001
            })
        ));
        let mut admission = ProbabilityDocumentLimits {
            storage_bytes: 0,
            ..limits()
        };
        let large_key = large_key(375_000);
        let valid = mutate(|value| {
            value["values"][0]["state"] = json!(URL_SAFE_NO_PAD.encode(large_key.as_bytes()));
        });
        loop {
            match read_probability_certificate(&valid, admission, &Cancel::new()) {
                Ok(_) => break,
                Err(ProbabilityDocumentError::Limit {
                    limit: ProbabilityDocumentLimit::StorageBytes,
                    bound,
                    actual,
                }) => {
                    assert_eq!(bound, admission.storage_bytes);
                    assert!(
                        actual > bound && actual <= limits().storage_bytes,
                        "actual reservation must advance within this fixture's finite ceiling"
                    );
                    admission.storage_bytes = actual;
                }
                Err(error) => panic!("the valid flat-key control must admit: {error:?}"),
            }
        }
        eprintln!(
            "QSL4938 storage-measure route=certificate-document-reader owner=canonical_reader decoded_input_bytes={} minimum_working_storage_bytes={} location=fsl-replay-certificate-check/src/probability_certificate/document.rs::storage_and_rational_text_are_admitted_before_rows_or_large_integers",
            valid.len(),
            admission.storage_bytes,
        );
        let inner = serde_json::to_vec(&vec![Value::Null; 100_000]).unwrap();
        let offered = mutate(|value| {
            value["values"][0]["state"] = json!(URL_SAFE_NO_PAD.encode(inner));
        });
        assert!(
            matches!(
                read_probability_certificate(&offered, admission, &Cancel::new()),
                Err(ProbabilityDocumentError::Limit {
                    limit: ProbabilityDocumentLimit::StorageBytes,
                    ..
                })
            ),
            "decoded key JSON must pass the same bounded admission before its tree is retained"
        );
    }

    #[trace("FR-201-AC-9")]
    #[test]
    fn every_row_collection_requires_strict_complete_key_order() {
        let mut document = document();
        let second = fixture_key(1);
        document.targets.push(second.clone());
        document.targets.sort();
        document.values.push(ExactProbabilityValue {
            state: second.clone(),
            value: rational(0),
        });
        document
            .values
            .sort_by(|left, right| left.state.cmp(&right.state));
        document.ranking.push((second, 0));
        document.ranking.sort();
        let bytes = write_probability_certificate(&document, limits(), &Cancel::new()).unwrap();
        for member in ["targets", "values", "ranking"] {
            for duplicate in [false, true] {
                let mut value: Value = serde_json::from_slice(&bytes).unwrap();
                let rows = if member == "targets" {
                    &mut value["objective"][member]
                } else {
                    &mut value[member]
                };
                let rows = rows.as_array_mut().unwrap();
                if duplicate {
                    let row = rows[0].clone();
                    rows.insert(0, row);
                } else {
                    rows.reverse();
                }
                let changed = canonical(&value, limits().bytes).unwrap();
                assert!(
                    matches!(
                        read_probability_certificate(&changed, limits(), &Cancel::new()),
                        Err(ProbabilityDocumentError::Malformed)
                    ),
                    "{member} duplicate={duplicate}"
                );
            }
        }
    }

    #[trace("FR-201-AC-11")]
    #[test]
    fn single_choice_exact_row_preserves_stops_and_measures_live_storage() {
        let root = fixture_key(0);
        let target = fixture_key(1);
        let wide = Rational::from_parts(
            &Integer::one(),
            &fsl_replay_base::test_support::fixture_integer(
                "1606938044258990275541962092341162602522202993782792835301376",
            ),
            fsl_replay_base::test_support::fixture_bounds(),
            fsl_replay_base::test_support::fixture_storage(),
        )
        .unwrap();
        let values = BTreeMap::from([(target.clone(), wide)]);
        let value = &values[&target];
        let choice = vec![ProbabilityEdge {
            target,
            probability: rational(1),
        }];
        let graph = CheckerGraph {
            initial_states: vec![root.clone()],
            initial: root.clone(),
            actions_by_state: None,
            states: BTreeMap::new(),
            scheduler_actions: Default::default(),
        };
        let mut choice = choice;
        for edges in [1, 5] {
            while choice.len() < edges {
                choice.push(ProbabilityEdge {
                    target: choice[0].target.clone(),
                    probability: rational(0),
                });
            }
            let visits_needed = u64::try_from(edges).unwrap();
            let run = |verify: bool, storage_bytes, visits, cancelled| {
                let cancel = Cancel::new();
                let limits = ProbabilityDocumentLimits {
                    scalar_bits: 256,
                    storage_bytes,
                    state_edge_visits: visits,
                    ..limits()
                };
                let bounds = ProbabilityBounds::new(&limits, &cancel);
                let meter = ProbabilityCheck::start(&bounds);
                let control = super::super::reward::RewardControl::new(&cancel);
                if cancelled {
                    cancel.cancel(filament_exact::CancelCause::Deadline);
                }
                let result = if verify {
                    EqualityCheck {
                        verify_supplied_rows: true,
                        graph: &graph,
                        values: &values,
                        objective: ProbabilityObjective::Workload,
                        bound: &Bound::AtLeast(rational(0)),
                        relation: ValueRelation::Exact,
                        named: None,
                        reward: None,
                        limits,
                        cancel: &cancel,
                        meter: &meter,
                        control: &control,
                    }
                    .exact_action_holds(&root, &choice, value)
                } else {
                    meter.visit_edges(choice.len()).and_then(|()| {
                        action_sum(
                            &root, 0, &choice, &values, None, limits, &cancel, &meter, &control,
                        )
                        .map(|sum| &sum == value)
                    })
                };
                assert_eq!(meter.storage().live(), 0);
                result
            };
            for (visits, cancelled) in [(visits_needed - 1, false), (visits_needed, true)] {
                let stop = |verify| match run(verify, 4096, visits, cancelled) {
                    Err(ProbabilityDocumentError::Stopped(stop)) => stop,
                    other => panic!("expected the first route stop, got {other:?}"),
                };
                assert_eq!(stop(true), stop(false));
            }
            for verify in [false, true] {
                // Advance to each denied live total. The final successful cap
                // is the peak, since every preceding smaller cap refused.
                let mut cap = 0;
                loop {
                    match run(verify, cap, visits_needed, false) {
                        Ok(true) => break,
                        Err(ProbabilityDocumentError::Stopped(stop)) => {
                            assert_eq!(stop.setting, Some("exact_prob.storage_bytes"));
                            assert_eq!(stop.bound, Some(cap));
                            let Some(filament_exact::Needed::Exact(next)) =
                                stop.needed.map(|n| n.amount)
                            else {
                                panic!("missing live total: {stop:?}")
                            };
                            assert!(next > cap && next <= 4096);
                            cap = next;
                        }
                        other => panic!("unexpected equality outcome: {other:?}"),
                    }
                }
                assert!(cap > 0);
                assert!(matches!(run(verify, cap - 1, visits_needed, false),
                Err(ProbabilityDocumentError::Stopped(stop))
                if stop.setting == Some("exact_prob.storage_bytes") && stop.bound == Some(cap - 1)
                    && stop.needed.map(|n| n.amount) == Some(filament_exact::Needed::Exact(cap))));
                eprintln!("QSL-5088 edges={edges} verify={verify} peak_live_bytes={cap} final_live_bytes=0");
            }
        }
    }

    #[trace("FR-201-AC-11", "FR-203-AC-13")]
    #[test]
    fn single_choice_exact_row_preserves_the_first_scalar_stop() {
        let fraction = fsl_replay_base::test_support::fixture_rational;
        let root = fixture_key(0);
        let graph = CheckerGraph {
            initial_states: vec![root.clone()],
            initial: root.clone(),
            actions_by_state: None,
            states: BTreeMap::new(),
            scheduler_actions: Default::default(),
        };
        for (bits, needed, entries) in [
            (
                8,
                14,
                vec![(1, 34, 251), (1, 38, 1), (16, 34, 1), (18, 38, 1)],
            ),
            (4, 5, vec![(1, 4, 5), (3, 4, 0)]),
            (4, 5, vec![(1, 4, 5), (1, 4, 1)]),
            (4, 5, vec![(1, 3, 1), (1, 4, 2), (5, 12, 0)]),
            (4, 5, vec![(1, 3, 1), (1, 4, 2), (1, 12, 1)]),
        ] {
            let mut values = BTreeMap::new();
            let mut choice = Vec::new();
            for (i, (n, d, successor)) in entries.into_iter().enumerate() {
                let target = large_key(i + 16);
                if successor != 0 {
                    values.insert(target.clone(), fraction(1, successor));
                }
                choice.push(ProbabilityEdge {
                    target,
                    probability: fraction(n, d),
                });
            }
            let edges = u64::try_from(choice.len()).unwrap();
            for visits in [edges - 1, edges] {
                let run = |verify: bool| {
                    let cancel = Cancel::new();
                    let limits = ProbabilityDocumentLimits {
                        scalar_bits: bits,
                        state_edge_visits: visits,
                        ..limits()
                    };
                    let bounds = ProbabilityBounds::new(&limits, &cancel);
                    let meter = ProbabilityCheck::start(&bounds);
                    let control = super::super::reward::RewardControl::new(&cancel);
                    let value = rational(1);
                    let outcome = if verify {
                        EqualityCheck {
                            verify_supplied_rows: true,
                            graph: &graph,
                            values: &values,
                            objective: ProbabilityObjective::Workload,
                            bound: &Bound::AtLeast(rational(0)),
                            relation: ValueRelation::Exact,
                            named: None,
                            reward: None,
                            limits,
                            cancel: &cancel,
                            meter: &meter,
                            control: &control,
                        }
                        .exact_action_holds(&root, &choice, &value)
                    } else {
                        meter.visit_edges(choice.len()).and_then(|()| {
                            action_sum(
                                &root, 0, &choice, &values, None, limits, &cancel, &meter, &control,
                            )
                            .map(|sum| sum == value)
                        })
                    };
                    let Err(ProbabilityDocumentError::Stopped(stop)) = outcome else {
                        panic!("expected ordered stop, got {outcome:?}");
                    };
                    assert_eq!(meter.storage().live(), 0);
                    assert!(
                        matches!(meter.visit(), Err(ProbabilityDocumentError::Stopped(next))
                        if next.needed.map(|n| n.amount) == Some(filament_exact::Needed::Exact(visits + 1)))
                    );
                    stop
                };
                let reference = run(false);
                assert_eq!(run(true), reference);
                let expected = if visits == edges { needed } else { edges };
                assert_eq!(
                    reference.needed.map(|n| n.amount),
                    Some(filament_exact::Needed::Exact(expected))
                );
            }
        }
    }

    #[trace("FR-201-AC-11")]
    #[test]
    fn single_choice_exact_row_checks_supplied_equality_and_zero_edge_target() {
        let root = fixture_key(0);
        let target = fixture_key(1);
        let fraction = fsl_replay_base::test_support::fixture_rational;
        let mut graph = CheckerGraph {
            initial_states: vec![root.clone()],
            initial: root.clone(),
            actions_by_state: None,
            states: BTreeMap::from([
                (
                    root.clone(),
                    CheckerState {
                        terminal: None,
                        choices: vec![vec![
                            ProbabilityEdge {
                                target: target.clone(),
                                probability: fraction(1, 2),
                            },
                            ProbabilityEdge {
                                target: root.clone(),
                                probability: fraction(1, 2),
                            },
                        ]],
                    },
                ),
                (
                    target.clone(),
                    CheckerState {
                        terminal: Some(true),
                        choices: Vec::new(),
                    },
                ),
            ]),
            scheduler_actions: Default::default(),
        };
        let cancel = Cancel::new();
        let limits = limits();
        let bounds = ProbabilityBounds::new(&limits, &cancel);
        let control = super::super::reward::RewardControl::new(&cancel);
        let check = |graph: &CheckerGraph,
                     values: &BTreeMap<ProbabilityProductKey, Rational>,
                     named: &BTreeSet<ProbabilityProductKey>| {
            check_document_equalities(EqualityCheck {
                verify_supplied_rows: true,
                graph,
                values,
                objective: ProbabilityObjective::Workload,
                bound: &Bound::AtLeast(fraction(1, 2)),
                relation: ValueRelation::Exact,
                named: Some(named),
                reward: None,
                limits,
                cancel: &cancel,
                meter: &ProbabilityCheck::start(&bounds),
                control: &control,
            })
        };
        let mut values =
            BTreeMap::from([(root.clone(), rational(1)), (target.clone(), rational(1))]);
        let named = BTreeSet::from([root.clone(), target.clone()]);
        assert!(matches!(
            check(&graph, &values, &named).unwrap(),
            ExactProbabilityCertificateCheck::Accepted(_)
        ));
        // The changed value still meets the threshold but fails the row equation.
        values.insert(root.clone(), fraction(3, 4));
        assert!(matches!(
            check(&graph, &values, &named).unwrap(),
            ExactProbabilityCertificateCheck::Rejected(ProbabilityCertificateRejection {
                rule: ProbabilityCertificateRule::InequalityFails,
                at: ProbabilityCertificateLocus::ProductState(key),
            }) if key == root
        ));

        graph.states.get_mut(&root).unwrap().choices[0][0].probability = rational(0);
        assert!(matches!(
            check(&graph, &values, &named),
            Err(ProbabilityDocumentError::Malformed)
        ));

        graph.states.get_mut(&root).unwrap().choices[0][1].probability = rational(1);
        values.remove(&target);
        let named = BTreeSet::from([root]);
        assert!(matches!(
            check(&graph, &values, &named),
            Err(ProbabilityDocumentError::Malformed)
        ));
    }

    #[trace("FR-201-AC-11")]
    #[test]
    fn bellman_arithmetic_charges_shared_work_and_result_storage() {
        let root = fixture_key(0);
        let target = fixture_key(1);
        let graph = CheckerGraph {
            initial_states: vec![root.clone()],
            initial: root.clone(),
            actions_by_state: None,
            states: BTreeMap::from([
                (
                    root.clone(),
                    CheckerState {
                        terminal: None,
                        choices: vec![vec![ProbabilityEdge {
                            target: target.clone(),
                            probability: rational(1),
                        }]],
                    },
                ),
                (
                    target.clone(),
                    CheckerState {
                        terminal: Some(true),
                        choices: Vec::new(),
                    },
                ),
            ]),
            scheduler_actions: Default::default(),
        };
        let values = BTreeMap::from([(root.clone(), rational(1)), (target.clone(), rational(1))]);
        let named = BTreeSet::from([root.clone(), target.clone()]);
        let check = |graph: &CheckerGraph,
                     limits: ProbabilityDocumentLimits,
                     values: &BTreeMap<ProbabilityProductKey, Rational>,
                     named: &BTreeSet<ProbabilityProductKey>| {
            let cancel = Cancel::new();
            let own_bounds = ProbabilityBounds::new(&limits, &cancel);
            let own_check = ProbabilityCheck::start(&own_bounds);
            let meter = &own_check;
            let control = super::super::reward::RewardControl::new(&cancel);
            let bound = Bound::AtLeast(rational(1));
            check_document_equalities(EqualityCheck {
                verify_supplied_rows: true,
                graph,
                values,
                objective: ProbabilityObjective::Minimum,
                bound: &bound,
                relation: ValueRelation::Exact,
                named: Some(named),
                reward: None,
                limits,
                cancel: &cancel,
                meter,
                control: &control,
            })
        };
        assert!(matches!(
            check(&graph, limits(), &values, &named).unwrap(),
            ExactProbabilityCertificateCheck::Accepted(_)
        ));
        let mut work = limits();
        work.state_edge_visits = 0;
        assert!(
            matches!(
                check(&graph, work, &values, &named),
                Err(ProbabilityDocumentError::Stopped(record))
                    if record.setting == Some(crate::probability_certificate::MAX_STATE_EDGE_VISITS)
                        && record.bound == Some(0)
            ),
            "the equality stage's visit count must stop"
        );
        // A terminal state has no edge, and is a visit of its own.
        let terminal_graph = CheckerGraph {
            initial_states: vec![target.clone()],
            initial: target.clone(),
            actions_by_state: None,
            states: BTreeMap::from([(
                target.clone(),
                CheckerState {
                    terminal: Some(true),
                    choices: Vec::new(),
                },
            )]),
            scheduler_actions: Default::default(),
        };
        assert!(
            matches!(
                check(&terminal_graph, work, &values, &BTreeSet::from([target.clone()])),
                Err(ProbabilityDocumentError::Stopped(record))
                    if record.setting == Some(crate::probability_certificate::MAX_STATE_EDGE_VISITS)
                        && record.bound == Some(0)
            ),
            "a terminal state is counted"
        );
        // A successor value beyond the inline integer range: copying it takes
        // bytes from the check's storage owner. Only the root is named, so the
        // copy is the first thing the pass does with that value.
        let large = filament_exact::Rational::from_parts(
            &fsl_replay_base::test_support::fixture_integer(
                "1606938044258990275541962092341162602522202993782792835301376",
            ),
            &filament_exact::Integer::one(),
            fsl_replay_base::test_support::fixture_bounds(),
            fsl_replay_base::test_support::fixture_storage(),
        )
        .expect("fixture rational is admissible");
        let large_values = BTreeMap::from([(root.clone(), rational(1)), (target.clone(), large)]);
        let mut storage = limits();
        // Wide enough for the 201-bit value, so storage is what stops it.
        storage.scalar_bits = 256;
        storage.storage_bytes = 0;
        assert!(
            matches!(
                check(&graph, storage, &large_values, &BTreeSet::from([root.clone()])),
                Err(ProbabilityDocumentError::Stopped(record))
                    if record.setting == Some("exact_prob.storage_bytes")
                        && record.bound == Some(0)
            ),
            "the check's storage owner must stop"
        );
    }

    #[trace("FR-201-AC-9")]
    #[test]
    fn malformed_rows_rationals_fields_and_keys_are_not_normalized() {
        let mutations: Vec<Vec<u8>> = vec![
            mutate(|v| {
                let row = v["values"][0].clone();
                v["values"].as_array_mut().unwrap().push(row);
            }),
            mutate(|v| {
                v["values"][0]["value"] = json!({"numerator":"2", "denominator":"4"});
            }),
            mutate(|v| {
                v["values"][0]["value"]["denominator"] = json!("0");
            }),
            mutate(|v| {
                v["values"][0]["value"]["denominator"] = json!("-1");
            }),
            mutate(|v| {
                v["values"][0]["value"]["numerator"] = json!("01");
            }),
            mutate(|v| {
                v["values"][0]["value"]["numerator"] = json!("-0");
            }),
            mutate(|v| {
                v.as_object_mut().unwrap().remove("ranking");
            }),
            mutate(|v| {
                v["extra"] = json!(true);
            }),
            mutate(|v| {
                v["values"][0]["value"]["extra"] = json!(true);
            }),
            mutate(|v| {
                v["ranking"][0]["rank"] = json!(MAX_COUNT + 1);
            }),
            mutate(|v| {
                let key = v["values"][0]["state"].as_str().unwrap().to_owned();
                v["values"][0]["state"] = json!(format!("{key}="));
            }),
            mutate(|v| {
                v["values"][0]["state"] = json!(URL_SAFE_NO_PAD.encode(br#"["model-only"]"#));
            }),
        ];
        for bytes in mutations {
            assert!(
                read_probability_certificate(&bytes, limits(), &Cancel::new()).is_err(),
                "malformed evidence must refuse: {}",
                String::from_utf8_lossy(&bytes)
            );
        }
        let bytes = bytes();
        let duplicate = [b"{\"kind\":\"exact\",".as_slice(), bytes.get(1..).unwrap()].concat();
        assert!(read_probability_certificate(&duplicate, limits(), &Cancel::new()).is_err());
        let whitespace = [b" ".as_slice(), bytes.as_slice()].concat();
        assert!(matches!(
            read_probability_certificate(&whitespace, limits(), &Cancel::new()),
            Err(ProbabilityDocumentError::Noncanonical)
        ));
        assert!(read_probability_certificate(&[0xff], limits(), &Cancel::new()).is_err());
    }

    #[trace("FR-201-AC-9", "FR-201-AC-11")]
    #[test]
    fn unsupported_profiles_and_cancelled_or_exhausted_reads_have_no_evidence() {
        for bytes in [
            mutate(|v| {
                v["kind"] = json!("lower");
            }),
            mutate(|v| {
                v["objective"]["profile"] = json!("future/v2");
            }),
            mutate(|v| {
                v["objective"]["optimization"] = json!("guess");
            }),
        ] {
            assert!(matches!(
                read_probability_certificate(&bytes, limits(), &Cancel::new()),
                Err(ProbabilityDocumentError::Unsupported)
            ));
        }
        let bytes = bytes();
        assert!(matches!(read_probability_certificate(
                &bytes,
                ProbabilityDocumentLimits {
                    bytes: u64::try_from(bytes.len()).unwrap() - 1,
                    ..limits()
                },
                &Cancel::new()
            ), Err(ProbabilityDocumentError::Limit { limit, bound, actual }) if (limit, bound, actual) == (ProbabilityDocumentLimit::Bytes, u64::try_from(bytes.len()).unwrap() - 1, u64::try_from(bytes.len()).unwrap())));
        assert!(matches!(read_probability_certificate(
                &bytes,
                ProbabilityDocumentLimits {
                    states: 0,
                    ..limits()
                },
                &Cancel::new()
            ), Err(ProbabilityDocumentError::Limit { limit, bound, actual }) if (limit, bound, actual) == (ProbabilityDocumentLimit::States, 0, 1)));
        assert!(matches!(read_probability_certificate(
                &bytes,
                ProbabilityDocumentLimits {
                    scalar_bits: 0,
                    ..limits()
                },
                &Cancel::new()
            ), Err(ProbabilityDocumentError::Limit { limit, bound, actual }) if (limit, bound, actual) == (ProbabilityDocumentLimit::RationalBits, 0, 1)));
        for cause in [CancelCause::Requested, CancelCause::Deadline] {
            let cancel = Cancel::new();
            cancel.cancel(cause);
            assert!(
                matches!(read_probability_certificate(&bytes, limits(), &cancel), Err(ProbabilityDocumentError::Cancelled(actual)) if actual == cause)
            );
        }
    }
}
