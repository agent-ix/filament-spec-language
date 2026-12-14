// SPDX-License-Identifier: AGPL-3.0-or-later
//! The probability document's ceilings, exhausted-setting names, timed
//! objective metadata and refusals. The certificate reader, writer and
//! checker are in the parent module.

use crate::exact_probabilistic::ProbabilityWitnessError;
use crate::limits::model_check_limits::ExactProbLimits;
use crate::result::terminal_data::ModelCheckLimit;
use filament_exact::{Cancel, CancelCause};
use fsl_eval::simulation::model::ModelSystem;
use ix_trace_rs::implements;

use crate::probability_certificate::timed_chain::vocabulary::{ChainRefusal, TimedChain};
use crate::product_action::{ProbabilityProductKey, Schedule};
use crate::proof_result::certificate_refusals::ExactProbabilityGraphError;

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
    pub fn model_limit(self) -> ModelCheckLimit {
        match self {
            Self::Bytes => ModelCheckLimit::CertificateMaxBytes,
            Self::StorageBytes => ModelCheckLimit::CertificateMaxWorkingBytes,
            Self::States => ModelCheckLimit::ExactProbMaxStates,
            Self::Edges => ModelCheckLimit::ExactProbMaxTransitions,
            Self::RationalBits => ModelCheckLimit::ExactProbMaxRationalBits,
            Self::Rank => ModelCheckLimit::CertificateMaxRank,
        }
    }

    /// The configured setting named by a stopped check.
    pub fn setting(self) -> &'static str {
        self.model_limit().setting()
    }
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
    pub fn interval_scalar_setting(limits: &ExactProbLimits) -> (ModelCheckLimit, u64) {
        let widened =
            INTERVAL_BITS_PER_PRECISION_BIT.saturating_mul(u64::from(limits.max_precision_bits));
        if widened > limits.max_rational_bits {
            (
                ModelCheckLimit::ExactProbMaxPrecisionBits,
                u64::from(limits.max_precision_bits),
            )
        } else {
            (
                ModelCheckLimit::ExactProbMaxRationalBits,
                limits.max_rational_bits,
            )
        }
    }
}

/// Internal operations on [`ProbabilityDocumentLimits`] used by higher replay layers.
#[doc(hidden)]
pub trait ProbabilityDocumentLimitsExt: Sized {
    /// Create a checker meter using this document's scalar accounting ceilings.
    fn accounting_meter(&self, cancel: &Cancel) -> filament_exact::Meter;
    fn accounting_meter_in_scope(
        &self,
        cancel: &Cancel,
        work: Option<&filament_exact::WorkScope>,
    ) -> filament_exact::Meter;
}

impl ProbabilityDocumentLimitsExt for ProbabilityDocumentLimits {
    fn accounting_meter(&self, cancel: &Cancel) -> filament_exact::Meter {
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
    KeyEncoding(fsl_foundation::diagnostic::EncodingRefusal),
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
    Build(Box<crate::exact_probabilistic::ExactProbBuildIssue>),
    /// The original build issue with spelling retained at its actual runtime.
    #[error("probability product build refused: {issue:?}")]
    BuildOutput {
        /// The unmodified native build issue.
        issue: Box<crate::exact_probabilistic::ExactProbBuildIssue>,
        /// Its complete backend transition carrier.
        transition: crate::reference_codec::ReferenceOutput,
    },
    /// Reference conversion retained the original typed catalog/resource cause.
    #[error(transparent)]
    ReferenceOutput(Box<crate::reference_codec::ReferenceOutputError>),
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
        let crate::exact_probabilistic::ExactProbBuildIssue::NotMarkov(cause) = issue.as_ref()
        else {
            return Self::Build(issue);
        };
        match crate::reference_codec::with_model_output_context(system, cancel, |scope| {
            scope.retain_transition(&cause.drawn_transition)
        }) {
            Ok(Some(Ok(transition))) => Self::BuildOutput { issue, transition },
            Ok(None) => Self::Build(issue),
            Ok(Some(Err(cause))) => Self::ReferenceOutput(Box::new(
                crate::reference_codec::ReferenceOutputError::Codec(cause),
            )),
            Err(cause) => Self::ReferenceOutput(Box::new(cause)),
        }
    }
}

impl From<fsl_eval::simulation::ExpansionStop> for ProbabilityDocumentError {
    fn from(stop: fsl_eval::simulation::ExpansionStop) -> Self {
        Self::Build(Box::new(
            crate::exact_probabilistic::ExactProbBuildIssue::Expansion(stop),
        ))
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
            fsl_eval::probabilistic::MeasureError::Undefined(cause) => Self::Build(Box::new(
                crate::exact_probabilistic::ExactProbBuildIssue::Predicate(
                    fsl_eval::simulation::model::ClauseOutcome::KernelUndefined(*cause),
                ),
            )),
            fsl_eval::probabilistic::MeasureError::Accounting(error) => Self::Accounting(error),
            fsl_eval::probabilistic::MeasureError::Broken(_) => Self::Malformed,
        }
    }
}

impl From<ProbabilityDocumentError> for ProbabilityWitnessError {
    #[implements("FR-921-AC-29")]
    fn from(error: ProbabilityDocumentError) -> Self {
        match error {
            ProbabilityDocumentError::Subject(failure) => Self::Subject(failure),
            ProbabilityDocumentError::Limit { limit, bound, .. } => Self::Limit {
                limit: limit.model_limit(),
                value: bound,
            },
            ProbabilityDocumentError::Cancelled(cause) => {
                Self::Graph(ExactProbabilityGraphError::Cancelled(cause))
            }
            ProbabilityDocumentError::Graph(error) => Self::Graph(error),
            ProbabilityDocumentError::Build(issue) => Self::Build(issue),
            ProbabilityDocumentError::Accounting(incomplete) => Self::Limit {
                limit: ModelCheckLimit::EvaluationMeter {
                    counter: incomplete.limit_kind,
                },
                value: incomplete.limit,
            },
            ProbabilityDocumentError::IntegerText { bit_bound, .. } => Self::Limit {
                limit: ModelCheckLimit::ExactProbMaxRationalBits,
                value: bit_bound,
            },
            _ => Self::Refused,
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

/// The seven closed General monitor stages. References retain complete native
/// keys; schedules retain their original raw canonical owner.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum GeneralLongRunControl {
    /// An original actual position.
    Ready {
        /// Predicate held at this position.
        held: bool,
    },
    /// Free waiting before the current plan is committed.
    Free {
        /// Predicate inherited from the actual position.
        held: bool,
        /// The original ready position, never a later free-wait position.
        ready: ProbabilityProductKey,
    },
    /// The full current Given vector, public before any free proposal.
    Given {
        /// Predicate inherited from the actual position.
        held: bool,
        /// Original ready position.
        ready: ProbabilityProductKey,
        /// Complete Given vector in strictly increasing Schedule order.
        given: Vec<(Schedule, u64)>,
    },
    /// Committed original minimum tie at the actual pre-fire corner.
    Fire {
        /// Predicate inherited from the actual position.
        held: bool,
        /// Original ready position.
        ready: ProbabilityProductKey,
        /// Immutable complete Given vector.
        given: Vec<(Schedule, u64)>,
        /// Original nonempty minimum tie in strictly increasing Schedule order.
        tie: Vec<Schedule>,
    },
    /// Physical waiting under one committed plan.
    Wait {
        /// Predicate inherited from the actual position.
        held: bool,
        /// Immutable target fire key.
        fire: ProbabilityProductKey,
    },
    /// Remaining due identities, retaining the original fire law.
    Tied {
        /// Predicate at the latest actual position.
        held: bool,
        /// Original fire key, never a previous tied key.
        fire: ProbabilityProductKey,
        /// Nonempty remaining due identities in strictly increasing order.
        remaining: Vec<Schedule>,
    },
    /// One selected operation with its public pending draw in the key.
    Operation {
        /// Predicate inherited from the physical pre-position.
        held: bool,
        /// Complete physical pre-position.
        physical_pre: ProbabilityProductKey,
        /// Original operation identity, including nonrandom arguments.
        identity: Box<Schedule>,
    },
}

impl GeneralLongRunControl {
    /// The held predicate; an inactive instance uses the false sentinel.
    #[implements("FR-920-AC-11", "FSpec-FR-725-AC-14")]
    pub fn held(&self) -> bool {
        match self {
            Self::Ready { held }
            | Self::Free { held, .. }
            | Self::Given { held, .. }
            | Self::Fire { held, .. }
            | Self::Wait { held, .. }
            | Self::Tied { held, .. }
            | Self::Operation { held, .. } => *held,
        }
    }
}
