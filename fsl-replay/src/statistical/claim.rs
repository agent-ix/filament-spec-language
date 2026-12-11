// SPDX-License-Identifier: AGPL-3.0-or-later
//! The claim and sampling data of a statistical request that the envelope
//! types carry: the claim form, the verdict's bound and the timed-sampling
//! settings. Planned for the envelopes crate (QSL-4182); `statistical`
//! re-exports them.

use filament_exact::Rational;

use crate::shared_wire::bound::verdict::BoundComparison;

/// The form of a probabilistic claim, as EN-4 decides it (ADR-024 PF-1 to
/// PF-6).
#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
pub enum ClaimForm {
    /// A probability bound over an event.
    Probability,
    /// A quantile of a measure, decided as a probability bound conditioned
    /// on activation (PF-4).
    Quantile,
    /// A mean of a fraction (PF-5); never decided by SPRT.
    MeanOfFraction,
    /// A long-run fraction (PF-6); decided only by the regenerative method.
    LongRunFraction,
}

impl ClaimForm {
    /// The `type` of the FR-413 claim-bound object a verdict of this form
    /// carries.
    #[must_use]
    pub const fn bound_type(self) -> &'static str {
        match self {
            Self::Probability => "probability",
            Self::Quantile => "quantile",
            Self::MeanOfFraction => "mean-of-fraction",
            Self::LongRunFraction => "long-run-fraction",
        }
    }

    /// Whether `method` decides this form (FR-189 "Methods", FR-190):
    /// regeneration decides exactly a long-run fraction, SPRT and
    /// Clopper–Pearson decide a probability bound or quantile, and Okamoto
    /// decides every form but a long-run fraction.
    pub const fn admits(self, method: StatisticalMethod) -> bool {
        match (self, method) {
            (Self::LongRunFraction, StatisticalMethod::Regenerative { .. })
            | (Self::Probability | Self::Quantile, StatisticalMethod::Sprt)
            | (Self::Probability | Self::Quantile, StatisticalMethod::ClopperPearson)
            | (
                Self::Probability | Self::Quantile | Self::MeanOfFraction,
                StatisticalMethod::Okamoto,
            ) => true,
            (
                Self::LongRunFraction,
                StatisticalMethod::Okamoto
                | StatisticalMethod::Sprt
                | StatisticalMethod::ClopperPearson,
            )
            | (
                Self::Probability | Self::Quantile | Self::MeanOfFraction,
                StatisticalMethod::Regenerative { .. },
            )
            | (Self::MeanOfFraction, StatisticalMethod::Sprt | StatisticalMethod::ClopperPearson) => {
                false
            }
        }
    }
}

/// The claim's own bound, `{type, comparison, threshold}` and, for a
/// quantile claim, its `level`, which a verdict carries (FR-410 `bound`).
/// The comparison and threshold are the claim's as written, never a
/// reduction of them.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct VerdictBound {
    /// The claim's form, which names the bound's `type`.
    pub form: ClaimForm,
    /// The claim's comparison.
    pub comparison: BoundComparison,
    /// The claim's threshold: a quantile claim's `c`.
    pub threshold: Rational,
    /// A quantile claim's level `q`; absent for every other form.
    pub level: Option<Rational>,
}

/// Caller-set settings for timed sampling (FR-254 Inputs).
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct TimedSampling {
    /// The exponent `q` of the `2^-q` uniform delay grid.
    pub q: u32,
    /// Maximum transitions allowed in one sample before its horizon.
    pub max_sample_steps: u64,
}

impl Default for TimedSampling {
    fn default() -> Self {
        Self {
            q: 64,
            max_sample_steps: 16_777_216,
        }
    }
}

/// How a request decides a claim from its samples (FR-189, FR-190;
/// ADR-024 ST-4, ST-5, ST-7, ST-11). A request setting, outside the obligation
/// identity (ST-8).
#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
pub enum StatisticalMethod {
    /// Okamoto's fixed-sample bound (ST-4).
    Okamoto,
    /// Wald's sequential probability ratio test (ST-5).
    Sprt,
    /// The exact binomial (Clopper–Pearson) test (ST-11).
    ClopperPearson,
    /// The regenerative ratio estimator for a long-run fraction (ST-7),
    /// closing at least `min_cycles` cycles per test before it decides.
    Regenerative {
        /// The fewest regeneration cycles a test closes before it decides.
        min_cycles: u64,
    },
}

impl StatisticalMethod {
    /// The coverage of the method's interval (ADR-024 SV-2): `Asymptotic`
    /// for the regenerative method, `FiniteSample` for the others.
    pub const fn coverage(self) -> Coverage {
        match self {
            Self::Okamoto | Self::Sprt | Self::ClopperPearson => Coverage::FiniteSample,
            Self::Regenerative { .. } => Coverage::Asymptotic,
        }
    }
}

/// Whether an interval's coverage is a finite-sample bound or a limit
/// (ADR-024 SV-2, RU-1).
#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
pub enum Coverage {
    /// Okamoto and SPRT: the error bounds hold at every sample size.
    FiniteSample,
    /// The regenerative method: coverage approaches the level as the cycle
    /// count grows.
    Asymptotic,
}

/// One activated sample's bounded measure (FR-189 "Per sample"; ADR-024
/// PF-2): its value, or censored, with no end within the window.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum MeasureValue {
    /// The measure's value, in the reward's own unit for an `accumulate`.
    Value(Rational),
    /// Activated with no end position: exceeds every finite threshold. The
    /// claim's finite window, when the producer recorded it.
    Censored {
        /// The finite step or time horizon that censored this measure.
        horizon: Option<MeasureHorizon>,
    },
}

/// The finite window that bounds a censored measure (FSpec FR-410).
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum MeasureHorizon {
    /// A horizon measured in model steps.
    Steps(u64),
    /// A horizon measured in the model's declared time unit.
    Time {
        /// The exact finite time horizon.
        value: Rational,
        /// The declared time unit.
        unit: String,
    },
}

/// Why a dense idle tail's completions are not decided (FSpec FR-420
/// "Undecided completions").
#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
pub enum IdleTailReason {
    /// A predicate or `when` guard of the form reads a clock.
    ClockPredicate,
    /// A timed formula.
    TimedFormula,
}

/// The `idle-tail-undecided` stop (FR-254 "Undecided completions"): the one
/// record the sampler writes and the run, settlement and wire carry.
#[derive(Clone, Debug, Eq, Hash, PartialEq)]
pub struct IdleTailUndecided {
    /// The canonical timed-state key at the idle tail's first position.
    pub state: fsl_eval::simulation::StateKey,
    /// Which kind of reading is not decided.
    pub reason: IdleTailReason,
}

impl IdleTailUndecided {
    /// The wire cause's name, which its writer and its reader share.
    pub const CAUSE: &'static str = "idle-tail-undecided";
}

impl IdleTailReason {
    /// The wire spelling.
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::ClockPredicate => "clock-predicate",
            Self::TimedFormula => "timed-formula",
        }
    }
}
