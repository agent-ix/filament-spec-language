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
