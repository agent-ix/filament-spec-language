// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-201's closed probability document profiles and strict JCS codec.

use base64::engine::general_purpose::URL_SAFE_NO_PAD;
use base64::Engine;
use ix_trace_rs::implements;
use serde::{Deserialize, Serialize};

use super::*;
use crate::ExactProbLimits;

#[cfg(feature = "test-support")]
thread_local! {
    static PRODUCT_KEY_MEMBERSHIP_CHECKS: std::cell::Cell<usize> = const { std::cell::Cell::new(0) };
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
#[cfg(not(feature = "test-support"))]
pub(crate) use fairness::BoundedFairProbabilityPhase;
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
mod key;
pub use general_long_run::{
    read_general_long_run_probability_certificate,
    read_general_long_run_reset_probability_certificate,
    write_general_long_run_probability_certificate,
    write_general_long_run_reset_probability_certificate, GeneralLongRunControl,
    GeneralLongRunDocument, ProbabilityLimitReading,
};
pub use key::digital_probability_product_key_with_delay;
pub(super) use key::{same_model_state_key, same_product_key};
mod mdp;
mod scheduler_choice;
#[cfg(feature = "test-support")]
pub use mdp::CyclicMdpProbabilityPhase;
#[cfg(not(feature = "test-support"))]
pub(crate) use mdp::CyclicMdpProbabilityPhase;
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
pub(super) mod long_run;
pub(super) mod reset_long_run;
pub use reset_long_run::{
    read_reset_long_run_probability_certificate, write_reset_long_run_probability_certificate,
    ResetLongRunAnchor, ResetLongRunControl, ResetLongRunDocument, ResetLongRunInterval,
    ResetLongRunProjection, ResetLongRunRealization, ResetLongRunScope, ResetLongRunSide,
};
mod partial;
pub(super) mod refutation;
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
    LongRunOptimization, LongRunPolicyChoice, LongRunPolicyRow, LongRunProbabilityComponent,
    LongRunProbabilityDocument, WeightedLongRunProbabilityDocument,
};
pub use refutation::SubsystemBoundKind;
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
mod unit;
mod value_bounds;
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
pub(super) use key::admit_general_node_with_scope;
pub(crate) use key::is_model_state_key;
pub(crate) use key::ModelKeyScope;
pub(super) use key::{
    activated_product_key, activated_product_key_with_budget, formula_product_key_with_budget,
    model_product_key, model_product_key_with_budget, pending_product_key_with_budget,
    reset_product_key_with_budget,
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

/// Caller-owned byte and working-storage ceilings for certificate transport.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct ProbabilityDocumentIoLimits {
    /// Maximum canonical certificate document bytes.
    pub bytes: u64,
    /// Maximum working bytes admitted by the canonical writer or reader.
    pub storage_bytes: u64,
}

impl Default for ProbabilityDocumentIoLimits {
    fn default() -> Self {
        let bytes = crate::CertificateCheckLimits::default().max_certificate_bytes;
        Self {
            bytes,
            storage_bytes: bytes,
        }
    }
}

/// A distinct exhausted ceiling in the closed certificate profile.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum ProbabilityDocumentLimit {
    /// Canonical input/output bytes.
    Bytes,
    /// Canonical writer or reader working-storage bytes.
    StorageBytes,
    /// Reachable product states or supplied state rows.
    States,
    /// Positive-probability product edges.
    Edges,
    /// Exact rational numerator or denominator bits.
    RationalBits,
    /// The profile's maximum representable progress rank.
    Rank,
}

impl ProbabilityDocumentLimit {
    /// Shared incomplete-result vocabulary for this actual exhausted ceiling.
    pub fn model_limit(self) -> crate::ModelCheckLimit {
        match self {
            Self::Bytes => crate::ModelCheckLimit::CertificateMaxBytes,
            Self::StorageBytes => crate::ModelCheckLimit::CertificateMaxWorkingBytes,
            Self::States => crate::ModelCheckLimit::ExactProbMaxStates,
            Self::Edges => crate::ModelCheckLimit::ExactProbMaxTransitions,
            Self::RationalBits => crate::ModelCheckLimit::ExactProbMaxRationalBits,
            Self::Rank => crate::ModelCheckLimit::CertificateMaxRank,
        }
    }

    /// The configured setting named by a stopped check.
    pub fn setting(self) -> &'static str {
        self.model_limit().setting()
    }
}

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
#[derive(Clone, Debug, Eq, PartialEq)]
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

/// The checked timed route emitted in a timed-product certificate.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum TimedProbabilityRoute {
    /// The closed integer-scale clock product.
    Digital,
    /// The fractional clock-region product.
    Region,
}

/// The checked temporal form represented by a timed-product certificate.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum TimedProbabilityForm {
    /// Unbounded reachability.
    Reach,
    /// Unbounded until.
    Until,
    /// Unbounded always.
    Always,
    /// A bounded deadline event.
    Deadline,
    /// A bounded-window monitor.
    BoundedWindow,
    /// Expected elapsed time.
    ExpectedElapsed,
    /// An elapsed-time quantile transform.
    ElapsedQuantile,
    /// A bounded Steps or Elapsed event comparison.
    BoundedMeasure,
    /// A `steps` or `accumulate` measure within a time horizon, or a
    /// weighted fraction over `[0, h]`, read `on origin` (FR-920).
    TimeWindowMeasure,
}

/// FR-920's checker-compared timed objective metadata.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct TimedProbabilityObjective {
    /// The required digital or region semantics.
    pub route: TimedProbabilityRoute,
    /// The checked time unit's existing NodeId.
    pub unit: filament_exact::NodeKey,
    /// FR-204's least common denominator, before region subdivision.
    pub scale: u64,
    /// The timed formula shape.
    pub form: TimedProbabilityForm,
    /// The refuting chain of an expected-elapsed bound, for a refutation
    /// document; absent for a value certificate.
    pub chain: Option<TimedChain>,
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

/// Caller ceilings for certificate admission and independent graph checking.
#[derive(Clone, Copy, Debug)]
pub struct ProbabilityDocumentLimits {
    /// Maximum document bytes, for both reading and writing.
    pub bytes: u64,
    /// Canonical JSON writer or reader working-storage ceiling in bytes.
    pub storage_bytes: u64,
    /// Maximum checker graph states and certificate rows.
    pub states: usize,
    /// Maximum checker graph edges.
    pub edges: usize,
    /// Maximum numerator or denominator bits.
    pub scalar_bits: u64,
    /// Shared exact-arithmetic accounting ceilings, including work and storage.
    pub accounting: filament_exact::ScalarLimits,
}

/// The scalar bits a document may carry per bit of interval precision. A
/// value-bounds interval's ends lie on a `2^-precision_bits` grid and the
/// checker multiplies them into the product's probabilities, so the exact
/// pass's `max_rational_bits` alone cannot bound documents written at the
/// caller's `max_precision_bits`.
const INTERVAL_BITS_PER_PRECISION_BIT: u64 = 16;

impl ProbabilityDocumentLimits {
    /// Create a checker meter using this document's scalar accounting ceilings.
    pub(crate) fn accounting_meter(&self, cancel: &Cancel) -> filament_exact::Meter {
        filament_exact::Meter::new(self.accounting).with_cancel(cancel.clone())
    }

    fn accounting_meter_in_scope(
        &self,
        cancel: &Cancel,
        work: Option<&filament_exact::WorkScope>,
    ) -> filament_exact::Meter {
        work.map_or_else(
            || filament_exact::Meter::new(self.accounting),
            |scope| scope.meter(),
        )
        .with_cancel(cancel.clone())
    }

    /// Project the existing exact-probability ceilings into the document checker
    /// while retaining the caller's actual scalar accounting scope.
    pub fn for_exact(limits: &ExactProbLimits, accounting: filament_exact::ScalarLimits) -> Self {
        Self {
            bytes: limits.document.bytes,
            storage_bytes: limits.document.storage_bytes,
            states: limits.model.limits.max_states,
            edges: limits.model.limits.max_transitions,
            scalar_bits: limits.max_rational_bits,
            accounting,
        }
    }

    /// The ceilings of a dyadic value-bounds document: `for_exact`'s, with the
    /// scalar bound widened to the larger of `max_rational_bits` and
    /// `INTERVAL_BITS_PER_PRECISION_BIT` times `max_precision_bits`.
    pub fn for_interval(
        limits: &ExactProbLimits,
        accounting: filament_exact::ScalarLimits,
    ) -> Self {
        Self {
            scalar_bits: limits.max_rational_bits.max(
                INTERVAL_BITS_PER_PRECISION_BIT
                    .saturating_mul(u64::from(limits.max_precision_bits)),
            ),
            ..Self::for_exact(limits, accounting)
        }
    }

    /// The setting that raises `for_interval`'s scalar bound, with its value:
    /// `max_precision_bits` when its widened term is the binding one,
    /// otherwise `max_rational_bits` (FR-255).
    pub fn interval_scalar_setting(limits: &ExactProbLimits) -> (crate::ModelCheckLimit, u64) {
        let widened =
            INTERVAL_BITS_PER_PRECISION_BIT.saturating_mul(u64::from(limits.max_precision_bits));
        if widened > limits.max_rational_bits {
            (
                crate::ModelCheckLimit::ExactProbMaxPrecisionBits,
                u64::from(limits.max_precision_bits),
            )
        } else {
            (
                crate::ModelCheckLimit::ExactProbMaxRationalBits,
                limits.max_rational_bits,
            )
        }
    }
}

/// The two workload states EN-5 refuses until the standard rules between FR-204's
/// `UnitDelay` plus one weighted `WorkloadResolve` and ADR-026 SD-1 and SD-3
/// (the scheduler picks each free identity's delay inside its window).
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum WorkloadFreeDelayRefusal {
    /// No given delay races and two or more free identities are enabled now.
    ManyFreeEnabled,
    /// A free identity enabled now is disabled after the unit delay.
    ClosesBeforeFiring,
}

impl WorkloadFreeDelayRefusal {
    /// The catalog code the refusal travels under.
    pub const fn code(self) -> filament_semantic_value::catalog::CatalogCode {
        match self {
            Self::ManyFreeEnabled => filament_semantic_value::catalog::CatalogCode::new(
                "unsupported_construct",
                "workload-free-delays-race",
            ),
            Self::ClosesBeforeFiring => filament_semantic_value::catalog::CatalogCode::new(
                "unsupported_construct",
                "workload-free-delay-window-closes",
            ),
        }
    }
}

/// One segment of a probability-document JSON wire path.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum ProbabilityDocumentPathSegment {
    /// An object member name.
    Member(String),
    /// An array element index.
    Index(usize),
}

/// Exact structured path to an invalid or missing wire member.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct ProbabilityDocumentWireLocus {
    /// Path segments from the document root to the member locus.
    pub path: Vec<ProbabilityDocumentPathSegment>,
}

/// A document never becomes accepted evidence when one of these occurs.
#[derive(Debug, thiserror::Error)]
pub enum ProbabilityDocumentError {
    /// Independent original-subject admission retained its native cause.
    #[error("probability certificate subject admission stopped: {0:?}")]
    Subject(Box<fsl_semantics::model::observation::AdmissionFailure>),
    /// At least one covered state has infinite selected expected reward.
    #[error("finite evidence cannot cover an infinite expected-reward state")]
    MixedInfiniteCoverage,
    /// Input is malformed or violates the closed wire contract.
    #[error("invalid_runtime_input: malformed probability certificate")]
    Malformed,
    /// A required evidence member was omitted.
    #[error("invalid_runtime_input: missing probability certificate member {0}")]
    MissingMember(&'static str),
    /// A required wire member is absent at the structured locus.
    #[error("invalid_runtime_input: missing probability certificate member at {locus:?}")]
    MissingMemberAt {
        /// Exact structured path to the absent member.
        locus: ProbabilityDocumentWireLocus,
    },
    /// A closed wire object contains an unrecognized member.
    #[error("invalid_runtime_input: unknown probability certificate member at {locus:?}")]
    UnknownMember {
        /// Exact structured path to the unrecognized member.
        locus: ProbabilityDocumentWireLocus,
    },
    /// A structurally invalid evidence row group.
    #[error("invalid_runtime_input: malformed probability certificate member {0}")]
    MalformedMember(&'static str),
    /// Bytes are valid JSON but not their RFC 8785 encoding.
    #[error("invalid_runtime_input: noncanonical probability certificate")]
    Noncanonical,
    /// The document selects a profile, optimization or kind outside this slice.
    #[error("unsupported probability certificate profile")]
    Unsupported,
    /// A reachable bottom component has no positive named weight.
    #[error("unsupported: ZeroWeightComponent")]
    ZeroWeightComponent {
        /// First complete key of the independently computed zero-weight component.
        state: ProbabilityProductKey,
    },
    /// A workload state where FR-204's `WorkloadResolve` reading and ADR-026
    /// SD-1 and SD-3 give different verdicts (see [`WorkloadFreeDelayRefusal`]).
    #[error("unsupported: workload free delay race ({0:?})")]
    WorkloadFreeDelays(WorkloadFreeDelayRefusal),
    /// Structural identity differs from the requested checked claim.
    #[error("conflicting_identity: probability certificate")]
    IdentityMismatch,
    /// Targets or optimization differ from the independently checked claim.
    #[error("invalid_runtime_input: probability certificate objective mismatch")]
    ObjectiveMismatch,
    /// A timed document's optimization spelling is not the checker's own
    /// (the route, unit, scale, form and targets stay `ObjectiveMismatch`).
    #[error("invalid_runtime_input: probability certificate optimization mismatch")]
    OptimizationMismatch,
    /// A refuting chain failed the checker's own replay or solve.
    #[error("probability certificate chain refused: {0:?}")]
    Chain(ChainRefusal),
    /// A caller byte, row or arithmetic ceiling was reached.
    #[error("probability certificate limit reached: {} ({actual} > {bound})", limit.setting())]
    Limit {
        /// Exhausted setting.
        limit: ProbabilityDocumentLimit,
        /// Caller ceiling.
        bound: u64,
        /// Actual required amount, including the refused growth.
        actual: u64,
    },
    /// Cancellation retains the caller's cause.
    #[error("probability certificate cancelled: {0:?}")]
    Cancelled(CancelCause),
    /// Shared exact arithmetic exhausted a named accounting charge.
    #[error("probability certificate arithmetic stopped: {0:?}")]
    Accounting(Box<filament_exact::Incomplete>),
    /// Decimal text proves that an integer exceeds the bit ceiling before parsing it.
    #[error(
        "exact_prob.max_rational_bits exhausted: {decimal_digits} decimal digits exceed the {bit_bound}-bit ceiling"
    )]
    IntegerText {
        /// Configured numerator/denominator bit ceiling.
        bit_bound: u64,
        /// Offered canonical decimal digit count; no large integer was constructed.
        decimal_digits: u64,
    },
    /// Independent subject admission or graph traversal stopped.
    #[error("probability certificate graph stopped: {0:?}")]
    Graph(ExactProbabilityGraphError),
    /// Raw or full-product identity encoding retained its actual owner refusal.
    #[error(transparent)]
    KeyEncoding(fsl_eval::simulation::EncodingRefusal),
    /// The owner could not represent a requested construction size.
    #[error("resource_exhausted: model key construction size overflow")]
    KeySizeOverflow,
    /// A key budget denied admission without retaining its caller cause.
    #[error("runtime_invariant: model key denial has no caller cause")]
    KeyDenied,

    /// The checked state predicate is undefined, with its original cause.
    #[error("probability certificate predicate undefined: {0:?}")]
    UndefinedPredicate(fsl_eval::temporal::UndefinedCause),
    /// Subject expansion or predicate admission retained its actual stop cause.
    #[error("probability certificate subject stopped: {0:?}")]
    Build(Box<crate::ExactProbBuildIssue>),
    /// The original build issue with spelling retained at its actual runtime.
    #[error("probability product build refused: {issue:?}")]
    BuildOutput {
        /// The unmodified native build issue.
        issue: Box<crate::ExactProbBuildIssue>,
        /// Its complete backend transition carrier.
        transition: crate::ReferenceOutput,
    },
    /// Reference conversion retained the original typed catalog/resource cause.
    #[error(transparent)]
    ReferenceOutput(Box<crate::ReferenceOutputError>),
}

impl From<fsl_eval::simulation::ExpansionStop> for ProbabilityDocumentError {
    fn from(stop: fsl_eval::simulation::ExpansionStop) -> Self {
        Self::Build(Box::new(crate::ExactProbBuildIssue::Expansion(stop)))
    }
}

impl ProbabilityDocumentError {
    /// Retain a native NotMarkov error's reference spelling before its actual
    /// runtime ends. Native callers without backend policy keep the original
    /// error. Every other error passes through unchanged.
    #[must_use]
    #[implements("FR-940-AC-61", "FR-277-AC-14")]
    pub fn retain_reference_output(self, system: &ModelSystem<'_>, cancel: &Cancel) -> Self {
        let Self::Build(issue) = self else {
            return self;
        };
        let crate::ExactProbBuildIssue::NotMarkov(cause) = issue.as_ref() else {
            return Self::Build(issue);
        };
        match crate::with_model_output_context(system, cancel, |scope| {
            scope.retain_transition(&cause.drawn_transition)
        }) {
            Ok(Some(Ok(transition))) => Self::BuildOutput { issue, transition },
            Ok(None) => Self::Build(issue),
            Ok(Some(Err(cause))) => {
                Self::ReferenceOutput(Box::new(crate::ReferenceOutputError::Codec(cause)))
            }
            Err(cause) => Self::ReferenceOutput(Box::new(cause)),
        }
    }
}

impl From<ChainRefusal> for ProbabilityDocumentError {
    fn from(refusal: ChainRefusal) -> Self {
        Self::Chain(refusal)
    }
}

impl From<fsl_eval::probabilistic::MeasureError> for ProbabilityDocumentError {
    fn from(error: fsl_eval::probabilistic::MeasureError) -> Self {
        match error {
            fsl_eval::probabilistic::MeasureError::Undefined(cause) => {
                Self::Build(Box::new(crate::ExactProbBuildIssue::Predicate(
                    fsl_eval::simulation::model::ClauseOutcome::KernelUndefined(*cause),
                )))
            }
            fsl_eval::probabilistic::MeasureError::Accounting(error) => Self::Accounting(error),
            fsl_eval::probabilistic::MeasureError::Broken(_) => Self::Malformed,
        }
    }
}

impl From<ExactProbabilityGraphError> for ProbabilityDocumentError {
    fn from(error: ExactProbabilityGraphError) -> Self {
        match error {
            ExactProbabilityGraphError::Cancelled(cause) => Self::Cancelled(cause),
            ExactProbabilityGraphError::ClaimNotBound => Self::IdentityMismatch,
            ExactProbabilityGraphError::Cycle
            | ExactProbabilityGraphError::UnsupportedDraw
            | ExactProbabilityGraphError::UnsupportedInitial
            | ExactProbabilityGraphError::UnsupportedBinding
            | ExactProbabilityGraphError::UnsupportedClaimForm => Self::Unsupported,
            other => Self::Graph(other),
        }
    }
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
    meter: &mut filament_exact::Meter,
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

#[ix_trace_rs::string_edge]
#[implements("FR-203-AC-32", "FR-204-AC-21")]
fn read_timed_objective(
    wire: WireTimedObjective,
    bits: u64,
    meter: &mut filament_exact::Meter,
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
    let unit = read_timed_unit(wire.unit.get())?;
    Ok(TimedProbabilityObjective {
        route,
        unit,
        scale,
        form,
        chain,
    })
}

fn read_timed_unit(bytes: &str) -> Result<filament_exact::NodeKey, ProbabilityDocumentError> {
    let unit: Value = serde_json::from_str(bytes)
        .map_err(|_| ProbabilityDocumentError::MalformedMember("objective"))?;
    let Some(parts) = unit.as_array().filter(|parts| parts.len() == 2) else {
        return Err(ProbabilityDocumentError::MalformedMember("objective"));
    };
    if parts[0] != "declared" {
        return Err(ProbabilityDocumentError::MalformedMember("objective"));
    }
    let unit = fsl_foundation::node_wire::node_key_from_json(&parts[1])
        .map_err(|_| ProbabilityDocumentError::MalformedMember("objective"))?;
    Ok(unit)
}

/// Read the same declared-unit descriptor with the original caller's native
/// identity admission, without constructing a recursive JSON value tree.
#[implements("FR-921-AC-33", "FSpec-FR-725-AC-14")]
fn read_timed_unit_with_budget(
    bytes: &str,
    budget: &mut dyn filament_exact::IntegerDecimalBudget,
) -> Result<filament_exact::NodeKey, fsl_foundation::node_wire::NodeWireError> {
    use fsl_foundation::node_wire::{node_key_from_text_with_budget, NodeWireError};
    budget
        .work(u64::try_from(bytes.len()).unwrap_or(u64::MAX))
        .map_err(|_| NodeWireError::Denied)?;
    budget
        .reserve(bytes.len().saturating_mul(2))
        .map_err(|_| NodeWireError::Denied)?;
    let (tag, node): (&str, Box<serde_json::value::RawValue>) =
        serde_json::from_str(bytes).map_err(|_| NodeWireError::Shape)?;
    if tag != "declared" {
        return Err(NodeWireError::Shape);
    }
    node_key_from_text_with_budget(node.get(), budget)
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

/// The shared closed conditioning payload. Each enclosing certificate family
/// still admits only the roles its original checked claim establishes.
#[derive(Clone, Debug, Eq, PartialEq, Serialize)]
#[serde(tag = "mode", deny_unknown_fields)]
pub enum ProbabilityConditional<D = Box<serde_json::value::RawValue>> {
    /// A conditional quotient with exact numerator and denominator parts.
    #[serde(rename = "ratio")]
    Ratio {
        /// Evidence for the joint activated numerator.
        numerator: D,
        /// Evidence for activation probability.
        denominator: D,
    },
    /// An exact post-activation envelope and original reset/activation proof.
    #[serde(rename = "optimum")]
    Optimum {
        /// Evidence rebuilt in the original first-activation role.
        post: D,
        /// Evidence establishing the original activation premise.
        reset: D,
    },
    /// Independent enumeration established that activation is unreachable.
    #[serde(rename = "vacuous")]
    Vacuous,
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields, bound(deserialize = "D: Deserialize<'de>"))]
struct ConditionalParts<D> {
    mode: String,
    #[serde(default, deserialize_with = "present_conditional_part")]
    numerator: Option<D>,
    #[serde(default, deserialize_with = "present_conditional_part")]
    denominator: Option<D>,
    #[serde(default, deserialize_with = "present_conditional_part")]
    post: Option<D>,
    #[serde(default, deserialize_with = "present_conditional_part")]
    reset: Option<D>,
}

#[implements("FR-920-AC-12")]
fn present_conditional_part<'de, D: Deserialize<'de>, De: serde::Deserializer<'de>>(
    deserializer: De,
) -> Result<Option<D>, De::Error> {
    D::deserialize(deserializer).map(Some)
}

impl<'de, D: Deserialize<'de>> Deserialize<'de> for ProbabilityConditional<D> {
    #[implements("FR-920-AC-12")]
    fn deserialize<De: serde::Deserializer<'de>>(deserializer: De) -> Result<Self, De::Error> {
        // An internally tagged enum buffers its payload, losing RawValue's
        // original octets. Read typed parts directly from the JSON stream.
        let parts = ConditionalParts::<D>::deserialize(deserializer)?;
        match (
            parts.mode.as_str(),
            parts.numerator,
            parts.denominator,
            parts.post,
            parts.reset,
        ) {
            ("ratio", Some(numerator), Some(denominator), None, None) => Ok(Self::Ratio {
                numerator,
                denominator,
            }),
            ("optimum", None, None, Some(post), Some(reset)) => Ok(Self::Optimum { post, reset }),
            ("vacuous", None, None, None, None) => Ok(Self::Vacuous),
            _ => Err(<De::Error as serde::de::Error>::custom(
                "closed conditional member set",
            )),
        }
    }
}

#[cfg(test)]
mod conditional_wire_tests {
    use super::ProbabilityConditional;
    use ix_trace_rs::trace;

    #[trace("FR-920-AC-12")]
    #[test]
    fn shared_conditional_payload_preserves_raw_parts_and_rejects_mixed_or_null_members() {
        let bytes = br#"{"mode":"ratio","numerator":{"value" : 1},"denominator":{"value":2}}"#;
        let ProbabilityConditional::Ratio {
            numerator,
            denominator,
        } = serde_json::from_slice::<ProbabilityConditional>(bytes).expect("typed raw parts")
        else {
            panic!("ratio role");
        };
        assert_eq!(numerator.get(), r#"{"value" : 1}"#);
        assert_eq!(denominator.get(), r#"{"value":2}"#);
        for bytes in [
            br#"{"mode":"vacuous","post":null}"#.as_slice(),
            br#"{"mode":"ratio","numerator":{},"denominator":{},"post":{}}"#,
            br#"{"mode":"ratio","numerator":{}}"#,
            br#"{"mode":"optimum","post":{},"reset":{},"extra":true}"#,
        ] {
            assert!(serde_json::from_slice::<ProbabilityConditional>(bytes).is_err());
        }
    }
}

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
                fsl_eval::simulation::EncodingRefusal::Allocation { requested },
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
                fsl_eval::simulation::EncodingRefusal::Allocation { requested },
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
    meter: &mut filament_exact::Meter,
    cancel: &Cancel,
) -> Result<Rational, ProbabilityDocumentError> {
    ratio_checked(wire, bits, meter, cancel, true)
}

fn reward_ratio(
    wire: WireRational,
    bits: u64,
    reward: bool,
    meter: &mut filament_exact::Meter,
    cancel: &Cancel,
) -> Result<Rational, ProbabilityDocumentError> {
    if !reward {
        return ratio(wire, bits, meter, cancel);
    }
    let value = ratio_checked(wire, bits, meter, cancel, false)?;
    if value < rational(0) {
        return Err(ProbabilityDocumentError::Malformed);
    }
    Ok(value)
}

/// FR-877: a quantile transform value `E[[activated] * ([M <= c] - q)]` lies in
/// `[-1, 1]`.
fn signed_unit_ratio(
    wire: WireRational,
    bits: u64,
    meter: &mut filament_exact::Meter,
    cancel: &Cancel,
) -> Result<Rational, ProbabilityDocumentError> {
    let value = ratio_checked(wire, bits, meter, cancel, false)?;
    if value < rational(-1) || value > rational(1) {
        return Err(ProbabilityDocumentError::Malformed);
    }
    Ok(value)
}

fn ratio_checked(
    wire: WireRational,
    bits: u64,
    meter: &mut filament_exact::Meter,
    cancel: &Cancel,
    probability: bool,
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
    let numerator: Integer = wire
        .numerator
        .parse()
        .map_err(|_| ProbabilityDocumentError::Malformed)?;
    let denominator: Integer = wire
        .denominator
        .parse()
        .map_err(|_| ProbabilityDocumentError::Malformed)?;
    if numerator.to_string() != wire.numerator
        || denominator.to_string() != wire.denominator
        || denominator <= Integer::from(0_i64)
    {
        return Err(ProbabilityDocumentError::Malformed);
    }
    if numerator.magnitude_bits() > bits || denominator.magnitude_bits() > bits {
        return Err(exceeded(
            ProbabilityDocumentLimit::RationalBits,
            bits,
            numerator.magnitude_bits().max(denominator.magnitude_bits()),
        ));
    }
    let value = arithmetic(
        filament_exact::RationalArithmetic::Divide(
            &Rational::from_integer(numerator),
            &Rational::from_integer(denominator),
        ),
        meter,
        cancel,
    )?;
    if value.numerator().to_string() != wire.numerator
        || value.denominator().to_string() != wire.denominator
        || probability && (value < rational(0) || value > rational(1))
    {
        return Err(ProbabilityDocumentError::Malformed);
    }
    Ok(value)
}

/// Read strictly canonical bytes without normalizing malformed evidence.
/// This admits representation only; acceptance requires checking a subject.
pub fn read_probability_certificate(
    bytes: &[u8],
    limits: ProbabilityDocumentLimits,
    cancel: &Cancel,
) -> Result<ProbabilityCertificateDocument, ProbabilityDocumentError> {
    let mut meter = filament_exact::Meter::new(limits.accounting).with_cancel(cancel.clone());
    read_document(bytes, limits, cancel, &mut meter)
}

fn read_document(
    bytes: &[u8],
    limits: ProbabilityDocumentLimits,
    cancel: &Cancel,
    meter: &mut filament_exact::Meter,
) -> Result<ProbabilityCertificateDocument, ProbabilityDocumentError> {
    read_document_profile(bytes, limits, cancel, meter, false, None, &mut 0, None)
}

/// Cancellation-aware working-byte budget for the canonical reader.
struct CancellableReadReservation<'a> {
    cancel: &'a Cancel,
    bound: u64,
    charged: u64,
    refused: Option<u64>,
}

impl filament_canonical::Reservation for CancellableReadReservation<'_> {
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
        Ok(())
    }
}

#[allow(clippy::too_many_arguments)]
#[implements("FR-877-AC-6", "FR-921-AC-16")]
#[implements("FR-877-AC-5", "FR-877-AC-16")]
fn read_document_profile(
    bytes: &[u8],
    limits: ProbabilityDocumentLimits,
    cancel: &Cancel,
    meter: &mut filament_exact::Meter,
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
    )
}

#[allow(clippy::too_many_arguments)]
#[ix_trace_rs::string_edge]
#[implements("FR-196-AC-15", "FR-921-AC-33", "FSpec-FR-725-AC-15")]
fn read_document_profile_in_role(
    bytes: &[u8],
    limits: ProbabilityDocumentLimits,
    cancel: &Cancel,
    meter: &mut filament_exact::Meter,
    cyclic_mdp: bool,
    fairness: Option<&mut Vec<fairness::Record>>,
    storage: &mut u64,
    positive_infinity_values: Option<&mut Vec<ProbabilityProductKey>>,
    general_activation: bool,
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
        admission
            .read_identity(
                bytes,
                filament_semantic_value::identity_limits::IdentityLimits {
                    input_bytes: limits.bytes,
                },
            )
            .map_err(|error| admission.refusal(error))?
    } else {
        let mut reservation = CancellableReadReservation {
            cancel,
            bound: limits.storage_bytes,
            charged: 0,
            refused: None,
        };
        let parsed = match filament_canonical::read_with_reservation(
            bytes,
            limits.bytes,
            &mut reservation,
        ) {
            Ok(parsed) => parsed,
            Err(filament_canonical::ReadError::ReservationDenied { .. }) => {
                if let Some(cause) = cancel.cause() {
                    return Err(ProbabilityDocumentError::Cancelled(cause));
                }
                return Err(exceeded(
                    ProbabilityDocumentLimit::StorageBytes,
                    limits.storage_bytes,
                    reservation.refused.unwrap_or(u64::MAX),
                ));
            }
            Err(_) => return Err(ProbabilityDocumentError::Malformed),
        };
        parsed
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
        filament_exact::IntegerDecimalBudget::work(
            &mut admission,
            u64::try_from(bytes.len()).unwrap_or(u64::MAX),
        )
        .map_err(|_| admission.refusal(fsl_eval::simulation::model::ModelKeyError::Denied))?;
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
            model: fsl_foundation::node_wire::node_key_from_text(model.get())
                .map_err(|_| ProbabilityDocumentError::Malformed)?,
            name: filament_exact::Identifier::new(name)
                .map_err(|_| ProbabilityDocumentError::Malformed)?,
            unit: unit::read(unit.get().as_bytes(), limits, cancel)?,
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
    let node = fsl_foundation::node_wire::node_key_from_text(wire.identity.node_id.get())
        .map_err(|_| ProbabilityDocumentError::Malformed)?;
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
    for row in wire.values {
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
            WireExpectedValue::Rational(value) => values.push(ExactProbabilityValue {
                state,
                value: if signed_unit_profile {
                    signed_unit_ratio(value, limits.scalar_bits, meter, cancel)?
                } else {
                    reward_ratio(
                        value,
                        limits.scalar_bits,
                        reward_profile || extended_timed_value_profile,
                        meter,
                        cancel,
                    )?
                },
            }),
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
            let scope = ModelKeyScope::new(
                filament_semantic_value::identity_limits::IdentityLimits::default(),
                &mut admission,
                cancel,
            );
            let order = scope.compare(pair[0].state.as_bytes(), pair[1].state.as_bytes());
            drop(scope);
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
    meter: &mut filament_exact::Meter,
    storage: &mut u64,
    control: &super::reward::RewardControl<'_>,
) -> Result<SubjectGraph, ProbabilityDocumentError> {
    use fsl_eval::simulation::model::{TimedSubjectRefusal, TimedSystem};
    if !super::claims_match_evaluator(system, claims) {
        return Err(ProbabilityDocumentError::IdentityMismatch);
    }
    let claim = bind_claim(claims, claim_facts(system), item, cancel)?;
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
        || !matches!(
            TimedSystem::for_subject(system, &claim.subject()),
            Err(TimedSubjectRefusal::NoTimedModel { .. })
        )
    {
        return Err(ProbabilityDocumentError::Unsupported);
    }
    if expand.is_some() && (allow_fair || !partial::admits(claim)) {
        return Err(ProbabilityDocumentError::Unsupported);
    }
    if allow_fair {
        fairness::admit(claim)?;
    }
    let bindings = claim_bindings(system, claim)?;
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
                    )
                }
                .map(|(graph, ranks)| (graph, Some(ranks))),
            )
        }
        _ => return Err(ProbabilityDocumentError::Unsupported),
    };
    let (graph, bounded_ranks) = enumerated.map_err(|error| match issue {
        Some(issue) => {
            ProbabilityDocumentError::Build(Box::new(issue)).retain_reference_output(system, cancel)
        }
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
    let (objective, bound) =
        violated.unwrap_or_else(|| (claim_objective(&claim.scheduler(), bound), bound.clone()));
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
    work: &filament_exact::WorkScope,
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
    work: Option<&filament_exact::WorkScope>,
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
    work: Option<&filament_exact::WorkScope>,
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
    )
}

#[allow(clippy::too_many_arguments)]
#[implements("FR-203-AC-30")]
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
    work: Option<&filament_exact::WorkScope>,
) -> Result<ExactProbabilityCertificateCheck, ProbabilityDocumentError> {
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
    )?;
    if let ExactProbabilityCertificateCheck::Accepted(accepted) = &mut check {
        if offer.side.is_some() {
            accepted.document = Some(bytes.into());
            accepted.bound = offer.side;
        }
    }
    Ok(check)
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
    work: Option<&filament_exact::WorkScope>,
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
    if let Some(outcome) = instancing_outcome(system, bind_claim(claims, claim_facts(system), item, cancel)?)? {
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
    let mut meter = limits.accounting_meter_in_scope(cancel, work);
    fair_control.phase(fairness::BoundedFairProbabilityPhase::Intake)?;
    let mut fairness_records = Vec::new();
    let mut positive_infinity_values = Vec::new();
    let mut storage = 0;
    let document = match read_document_profile(
        bytes,
        limits,
        cancel,
        &mut meter,
        false,
        Some(&mut fairness_records),
        &mut storage,
        Some(&mut positive_infinity_values),
    ) {
        Ok(document) => document,
        Err(error) => return document_admission_error(error),
    };
    if &document.identity != item {
        return Err(ProbabilityDocumentError::IdentityMismatch);
    }
    let claim = bind_claim(claims, claim_facts(system), item, cancel)?;
    if fairness_records.is_empty() != claim.fairness().is_empty() {
        return Err(ProbabilityDocumentError::ObjectiveMismatch);
    }
    if !fairness_records.is_empty() {
        let expected = fairness::checked_with_control(
            system,
            claim,
            limits,
            cancel,
            &mut meter,
            &mut storage,
            fair_control,
        )?;
        if !fairness::same(
            &expected,
            &fairness_records,
            limits,
            cancel,
            &mut meter,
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
            &mut meter,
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
            &mut meter,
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
            &mut meter,
            control,
        );
    }
    if !timed::formula_keys_admitted(
        &graph,
        &document.values,
        limits,
        cancel,
        &mut meter,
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
    let (values, named, partial) = match certificate_values(
        &graph,
        &certificate,
        cancel,
        bound_side == Some(SubsystemBoundKind::Lower),
    )? {
        CertificateValues::Complete(values) => {
            let named = values.keys().cloned().collect::<BTreeSet<_>>();
            (values, named, false)
        }
        CertificateValues::Partial { values, named } => (values, named, true),
        CertificateValues::Rejected(rejection) => {
            return Ok(ExactProbabilityCertificateCheck::Rejected(rejection));
        }
    };
    // FR-1042 "Document": over the explored part, or a subset of the whole
    // graph, a ranking has rows for named states only.
    if (explored || partial) && ranks.keys().any(|key| !named.contains(key)) {
        return Ok(malformed_ranking());
    }
    let reward_upper = reward.is_some() && bound_side == Some(SubsystemBoundKind::Upper);
    let reward_lower = reward.is_some() && bound_side == Some(SubsystemBoundKind::Lower);
    let ranked = !reward_lower && (bound_side != Some(SubsystemBoundKind::Upper) || reward_upper);
    for (key, state) in graph
        .states
        .iter()
        .filter(|(key, _)| ranked && named.contains(*key))
    {
        if !ranks.contains_key(key) {
            return Ok(
                if bounded_ranks.is_none()
                    && !document.cyclic_dtmc
                    && state.terminal.is_none()
                    && values.get(key).is_some_and(|value| *value > rational(0))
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
        for (key, actual) in expected
            .iter()
            .filter(|(key, _)| !partial || named.contains(*key))
        {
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
        .filter(|(key, _)| progress_checked && (!partial || named.contains(*key)))
    {
        poll(cancel)?;
        if partial && values.get(key).is_some_and(|value| *value == rational(0)) {
            continue;
        }
        if document.cyclic_dtmc && reward.is_some() {
            control.phase(super::reward::RewardProbabilityPhase::Progress)?;
            let rank = ranks.get(key).ok_or(ProbabilityDocumentError::Malformed)?;
            let progress = reward_rank_progress(
                state,
                *rank,
                &ranks,
                partial.then_some(&named),
                None,
                &mut meter,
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
            || values.get(key).is_some_and(|value| *value == rational(0))
        {
            continue;
        }
        let rank = ranks.get(key).ok_or(ProbabilityDocumentError::Malformed)?;
        let progress = state.choices.iter().flatten().any(|edge| {
            edge.probability > rational(0)
                && values
                    .get(&edge.target)
                    .is_some_and(|value| *value > rational(0))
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
        graph: &graph,
        values: &values,
        objective,
        bound: &bound,
        relation,
        named: &named,
        reward: reward.as_ref(),
        limits,
        cancel,
        meter: &mut meter,
        control,
    })?;
    if document.cyclic_dtmc && event.is_some() {
        let claim_bound = match &claim.form() {
            ProbForm::Reach { bound, .. } => bound,
            _ => return Err(ProbabilityDocumentError::Unsupported),
        };
        check =
            super::cyclic_state::claim_acceptance(check, claim_bound, limits, cancel, &mut meter)?;
    }
    if let ExactProbabilityCertificateCheck::Accepted(accepted) = &mut check {
        accepted.document = Some(bytes.into());
    }
    poll(cancel)?;
    Ok(check)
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
    meter: &mut filament_exact::Meter,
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
        if edge.probability > rational(0)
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
    meter: &mut filament_exact::Meter,
    control: &super::reward::RewardControl<'_>,
) -> Result<Rational, ProbabilityDocumentError> {
    let mut sum = rational(0);
    let mut mass = rational(0);
    for (edge_index, edge) in choice.iter().enumerate() {
        control.phase(super::reward::RewardProbabilityPhase::Arithmetic)?;
        if edge.probability < rational(0) {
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
            next.clone()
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
    if mass != rational(1) {
        return Err(ProbabilityDocumentError::Malformed);
    }
    Ok(sum)
}

#[allow(clippy::too_many_arguments)]
#[implements("FSpec-FR-412-AC-45", "FR-203-AC-24")]
#[implements("FR-201-AC-36", "FR-201-AC-37", "FR-201-AC-38", "FR-201-AC-91")]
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
    meter: &mut filament_exact::Meter,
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
                if edge.probability <= rational(0) {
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
                positive_reward_in_closed_states[source] |= cost > &rational(0);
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
        let negative = row.value < rational(0);
        let duplicate = values.contains_key(&row.state);
        if !graph_contains || negative || duplicate {
            return Err(ProbabilityDocumentError::MalformedMember("values"));
        }
        values.insert(row.state.clone(), row.value.clone());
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
            rational(0)
        } else {
            let choice = state
                .choices
                .first()
                .ok_or(ProbabilityDocumentError::Malformed)?;
            let mut sum = rational(0);
            for (edge_index, edge) in choice.iter().enumerate() {
                super::reward::visit(cancel, meter)?;
                if edge.probability == rational(0) {
                    continue;
                }
                if infinite.contains(&edge.target) {
                    return Ok(rejected(
                        ProbabilityCertificateRule::InequalityFails,
                        key.clone(),
                    ));
                }
                let continuation = values
                    .get(&edge.target)
                    .ok_or(ProbabilityDocumentError::Malformed)?;
                let cost = reward
                    .costs
                    .get(key)
                    .and_then(|choices| choices.first())
                    .and_then(|costs| costs.get(edge_index))
                    .ok_or(ProbabilityDocumentError::Malformed)?;
                sum = arithmetic(
                    filament_exact::RationalArithmetic::Add(
                        &sum,
                        &edge.probability.mul(&cost.add(continuation)),
                    ),
                    meter,
                    cancel,
                )?;
            }
            sum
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
        let value = values.get(root).cloned().unwrap_or_else(|| rational(0));
        let is_infinite = infinite.contains(root);
        selected_root = Some(match selected_root {
            None => (root.clone(), is_infinite, value),
            Some((previous_root, previous_infinite, previous)) => {
                let take = match objective {
                    ProbabilityObjective::Minimum | ProbabilityObjective::WorkloadMinimum => {
                        (!is_infinite && previous_infinite)
                            || (is_infinite == previous_infinite && value < previous)
                    }
                    ProbabilityObjective::Maximum | ProbabilityObjective::WorkloadMaximum => {
                        (is_infinite && !previous_infinite)
                            || (is_infinite == previous_infinite && value > previous)
                    }
                    ProbabilityObjective::Workload => {
                        return Err(ProbabilityDocumentError::Unsupported)
                    }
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
            Bound::AtLeast(threshold) => value >= *threshold,
            Bound::AtMost(threshold) => value <= *threshold,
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
    let mut check = check_threshold_at(&root, &values, bound, true, limits, cancel)?;
    if let ExactProbabilityCertificateCheck::Accepted(accepted) = &mut check {
        accepted.document = Some(bytes.into());
    }
    Ok(check)
}

struct EqualityCheck<'a, 'control> {
    graph: &'a CheckerGraph,
    values: &'a BTreeMap<ProbabilityProductKey, Rational>,
    objective: ProbabilityObjective,
    bound: &'a Bound,
    relation: ValueRelation,
    named: &'a BTreeSet<ProbabilityProductKey>,
    reward: Option<&'a super::reward::RewardGraph>,
    limits: ProbabilityDocumentLimits,
    cancel: &'a Cancel,
    meter: &'a mut filament_exact::Meter,
    control: &'a super::reward::RewardControl<'control>,
}

fn check_document_equalities(
    input: EqualityCheck<'_, '_>,
) -> Result<ExactProbabilityCertificateCheck, ProbabilityDocumentError> {
    let EqualityCheck {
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
        poll(cancel)?;
        if !named.contains(key) {
            continue;
        }
        let value = values.get(key).ok_or(ProbabilityDocumentError::Malformed)?;
        let expected = match state.terminal {
            Some(true) => rational(i64::from(reward.is_none())),
            Some(false) => rational(0),
            None => {
                if state.choices.is_empty()
                    || objective == ProbabilityObjective::Workload && state.choices.len() != 1
                {
                    return Err(ProbabilityDocumentError::Unsupported);
                }
                let mut expected: Option<Rational> = None;
                for (choice_index, choice) in state.choices.iter().enumerate() {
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
                            ProbabilityObjective::Minimum => previous.min(sum),
                            ProbabilityObjective::Maximum => previous.max(sum),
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
        if !state_relation.holds(value, &expected) {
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
    )
}

fn check_threshold(
    graph: &CheckerGraph,
    values: &BTreeMap<ProbabilityProductKey, Rational>,
    bound: &Bound,
    check_bound: bool,
    limits: ProbabilityDocumentLimits,
    cancel: &Cancel,
) -> Result<ExactProbabilityCertificateCheck, ProbabilityDocumentError> {
    check_threshold_at(&graph.initial, values, bound, check_bound, limits, cancel)
}

pub(super) fn check_threshold_at(
    initial_key: &ProbabilityProductKey,
    values: &BTreeMap<ProbabilityProductKey, Rational>,
    bound: &Bound,
    check_bound: bool,
    limits: ProbabilityDocumentLimits,
    cancel: &Cancel,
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
            Bound::AtLeast(threshold) => initial >= threshold,
            Bound::AtMost(threshold) => initial <= threshold,
        };
    if !meets {
        return Ok(rejected(
            ProbabilityCertificateRule::ThresholdMissed,
            initial_key.clone(),
        ));
    }
    poll(cancel)?;
    Ok(ExactProbabilityCertificateCheck::Accepted(
        ExactProbabilityAcceptance {
            initial_values: None,
            bound: None,
            policy: Vec::new(),
            certificate: ExactProbabilityCertificate {
                values: values
                    .iter()
                    .map(|(state, value)| ExactProbabilityValue {
                        state: state.clone(),
                        value: value.clone(),
                    })
                    .collect(),
            },
            document: None,
            value: initial.clone(),
            side: match bound {
                Bound::AtLeast(_) => ProbabilityBoundSide::AtLeast,
                Bound::AtMost(_) => ProbabilityBoundSide::AtMost,
            },
        },
    ))
}

pub(super) fn arithmetic(
    operation: filament_exact::RationalArithmetic<'_>,
    meter: &mut filament_exact::Meter,
    cancel: &Cancel,
) -> Result<Rational, ProbabilityDocumentError> {
    poll(cancel)?;
    match filament_exact::evaluate_rational_arithmetic(operation, None, meter) {
        filament_exact::Outcome::Completed(value) => Ok(value),
        filament_exact::Outcome::Incomplete(incomplete) => match cancel.tripped() {
            Some(cause) => Err(ProbabilityDocumentError::Cancelled(cause)),
            None => Err(ProbabilityDocumentError::Accounting(Box::new(incomplete))),
        },
        filament_exact::Outcome::Undefined(_) | filament_exact::Outcome::Refused(_) => {
            Err(ProbabilityDocumentError::Malformed)
        }
    }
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
        let mut meter = limits.accounting_meter(cancel);
        let mut storage = 0;
        return general_long_run::identity_with_budget(
            bytes,
            limits,
            cancel,
            &mut meter,
            &mut storage,
        );
    }
    Ok(read_probability_proof_document(bytes, limits, cancel)?
        .document()
        .identity
        .clone())
}

#[cfg(test)]
mod tests {
    use super::*;
    use ix_trace_rs::trace;

    #[trace("TC-636", "FR-282-AC-21")]
    #[test]
    fn cancellation_at_a_certificate_reader_charge_stops_parsing() {
        use std::sync::{
            atomic::{AtomicUsize, Ordering},
            Arc, OnceLock,
        };

        let slot = Arc::new(OnceLock::<Cancel>::new());
        let weak = Arc::downgrade(&slot);
        let polls = Arc::new(AtomicUsize::new(0));
        let observed = Arc::clone(&polls);
        let cancel = Cancel::observing(move || {
            if observed.fetch_add(1, Ordering::Relaxed) + 1 == 3 {
                weak.upgrade()
                    .expect("the slot remains owned during the read")
                    .get()
                    .expect("the cancellation handle is initialized")
                    .cancel(CancelCause::Requested);
            }
        });
        slot.set(cancel.clone())
            .expect("the cancellation handle is initialized once");

        assert!(matches!(
            read_probability_certificate(&bytes(), limits(), &cancel),
            Err(ProbabilityDocumentError::Cancelled(CancelCause::Requested))
        ));
        assert_eq!(polls.load(Ordering::Relaxed), 3);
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
        let mut reward = original.clone();
        reward.reward = Some(ProbabilityRewardObjective {
            model: reward.identity.node().clone(),
            name: filament_exact::Identifier::new("cost").unwrap(),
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
            accounting: crate::AccountingLimits::default().0,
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
            node = filament_exact::NodeKey::try_new(
                "unit".to_owned(),
                vec![filament_exact::PathSegment::Node(node)],
                0,
            )
            .unwrap();
        }
        for unit in [
            filament_exact::UnitId::declared(node.clone()),
            filament_exact::UnitId::compound(vec![(node, Integer::from(-1_i64))]),
            filament_exact::UnitId::compound(Vec::new()),
        ] {
            reward.reward = Some(ProbabilityRewardObjective {
                model: reward.identity.node().clone(),
                name: filament_exact::Identifier::new("cost").unwrap(),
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
        ProbabilityProductKey::for_model_state(None, model_bytes(index)).unwrap()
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
                    fsl_eval::simulation::EncodingRefusal::Allocation { requested: actual },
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
        ProbabilityProductKey::for_model_state(None, &bytes).unwrap()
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
        let ratio = |numerator: i64, denominator: i64| {
            Rational::new(numerator.into(), denominator.into()).expect("nonzero denominator")
        };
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
            node = filament_exact::NodeKey::new(
                "fixture",
                vec![filament_exact::PathSegment::Node(node)],
                ordinal,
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
        let check = |limits: ProbabilityDocumentLimits| {
            let cancel = Cancel::new();
            let mut meter =
                filament_exact::Meter::new(limits.accounting).with_cancel(cancel.clone());
            let control = super::super::reward::RewardControl::new(&cancel);
            let named = BTreeSet::from([root.clone(), target.clone()]);
            let bound = Bound::AtLeast(rational(1));
            check_document_equalities(EqualityCheck {
                graph: &graph,
                values: &values,
                objective: ProbabilityObjective::Minimum,
                bound: &bound,
                relation: ValueRelation::Exact,
                named: &named,
                reward: None,
                limits,
                cancel: &cancel,
                meter: &mut meter,
                control: &control,
            })
        };
        assert!(matches!(
            check(limits()).unwrap(),
            ExactProbabilityCertificateCheck::Accepted(_)
        ));
        let mut work = limits();
        work.accounting.work_units = 0;
        let mut storage = limits();
        storage.accounting.result_units = 0;
        for (limits, counter) in [
            (work, filament_exact::LimitKind::WorkUnits),
            (storage, filament_exact::LimitKind::ResultUnits),
        ] {
            let Err(ProbabilityDocumentError::Accounting(incomplete)) = check(limits) else {
                panic!("the actual shared arithmetic charge must stop");
            };
            assert_eq!(incomplete.limit_kind, counter);
            assert_eq!(incomplete.limit, 0);
        }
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
