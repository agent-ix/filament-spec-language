// SPDX-License-Identifier: AGPL-3.0-or-later
//! The part of a checked probabilistic claim EN-4 decides from (FR-189):
//! its form, the bound its counts are compared with, and its confidence
//! parameters; and the reduction of a quantile claim to a probability bound
//! over an event (ADR-024 PF-4).

use filament_checked::model::probabilistic::ProbScheduler;
use filament_exact::{Rational, Stop, StorageBox};
use fsl_replay_base::model_check::bound::verdict::BoundComparison;
use fsl_replay_base::statistical::claim::{ClaimForm, MeasureValue, VerdictBound};
use fsl_replay_base::statistical::verdict::StatisticalConfidence;
use fsl_replay_base::statistical::vocabulary::StatisticalRefusal;

use super::numbers::Numbers;

/// How a bound compares the true value with its threshold.
#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
pub enum Comparison {
    /// `>= θ`.
    AtLeast,
    /// `<= θ`.
    AtMost,
    /// `< θ`: the strict bound `quantile q of M >= c` reduces to
    /// (FR-189 "Per sample"). Decided as `<= θ`, except that an interval
    /// touching `θ` is never accepted.
    Below,
}

/// A bound on a probability, a mean fraction or a long-run fraction: the
/// comparison and a threshold in `(0, 1)`.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct ClaimBound {
    /// The comparison.
    pub comparison: Comparison,
    /// The threshold `θ`.
    pub threshold: StorageBox<Rational>,
}

impl ClaimBound {
    /// Whether the true value `value` meets the bound.
    ///
    /// # Errors
    ///
    /// The kernel stop of the ordering; no verdict is read then.
    pub fn holds(&self, value: &Rational, n: &Numbers<'_>) -> Result<bool, Stop> {
        Ok(match self.comparison {
            Comparison::AtLeast => n.ge(value, &self.threshold)?,
            Comparison::AtMost => n.le(value, &self.threshold)?,
            Comparison::Below => n.lt(value, &self.threshold)?,
        })
    }
}

/// What EN-4 needs of a checked probabilistic claim (FR-186's
/// `CheckedProbabilisticClaim`): its form, its bound and its confidence.
#[derive(Debug, Eq, PartialEq)]
pub struct StatisticalClaim {
    form: ClaimForm,
    bound: ClaimBound,
    confidence: StatisticalConfidence,
    /// The claim's own bound as a verdict writes it (FR-410 `bound`), fixed
    /// at construction: for a quantile its level, comparison and threshold
    /// as written, never the reduced `bound` the counts decide.
    verdict_bound: VerdictBound,
    /// Whether the checked claim selects the timed profile (FR-254).
    pub(crate) timed: bool,
    /// The checked finite horizon for a timed sample, in the model unit.
    timed_horizon: Option<filament_exact::Rational>,
}

/// Why a form, a bound and confidence parameters are not a claim EN-4
/// decides.
#[derive(Clone, Debug, Eq, PartialEq, thiserror::Error)]
pub enum ClaimRefusal {
    /// `θ − ι <= 0` or `θ + ι >= 1`: the indifference region leaves `(0, 1)`
    /// (FR-186 `invalid-confidence`), so SPRT's hypotheses are not
    /// probabilities.
    #[error("the indifference region about the threshold leaves (0, 1)")]
    NoIndifferenceRegion,
    /// A strict bound on a form other than a quantile.
    #[error("only a quantile claim reduces to a strict bound")]
    StrictBound,
    /// A quantile claim built without its written level.
    #[error("a quantile claim states its level and threshold: use `StatisticalClaim::quantile`")]
    QuantileWithoutLevel,
    /// The kernel stopped the exact arithmetic that checks the claim: no
    /// claim is read, and the stop is never a verdict.
    #[error("the claim's exact arithmetic stopped: {0:?}")]
    Stopped(Stop),
}

impl From<Stop> for ClaimRefusal {
    fn from(stop: Stop) -> Self {
        Self::Stopped(stop)
    }
}

impl StatisticalClaim {
    /// A probability, mean-of-fraction or long-run-fraction claim with
    /// `bound` and `confidence`.
    ///
    /// # Errors
    ///
    /// [`ClaimRefusal::NoIndifferenceRegion`] when `[θ − ι, θ + ι]` is not
    /// inside `(0, 1)`; [`ClaimRefusal::StrictBound`] for a
    /// [`Comparison::Below`] bound; [`ClaimRefusal::QuantileWithoutLevel`]
    /// for [`ClaimForm::Quantile`], which [`StatisticalClaim::quantile`]
    /// builds; [`ClaimRefusal::Stopped`] for a kernel stop.
    pub fn new(
        form: ClaimForm,
        bound: ClaimBound,
        confidence: StatisticalConfidence,
        n: &Numbers<'_>,
    ) -> Result<Self, ClaimRefusal> {
        if form == ClaimForm::Quantile {
            return Err(ClaimRefusal::QuantileWithoutLevel);
        }
        let comparison = match bound.comparison {
            Comparison::AtLeast => BoundComparison::GreaterOrEqual,
            Comparison::AtMost => BoundComparison::LessOrEqual,
            Comparison::Below => return Err(ClaimRefusal::StrictBound),
        };
        let verdict_bound = VerdictBound {
            form,
            comparison,
            threshold: n.copy(&bound.threshold)?,
            level: None,
        };
        Self::checked(form, bound, confidence, verdict_bound, n)
    }

    /// The claim `quantile level of M comparison threshold`, which the counts
    /// decide as its reduced bound ([`reduce_quantile`]) and a verdict states
    /// as written.
    ///
    /// # Errors
    ///
    /// [`ClaimRefusal::NoIndifferenceRegion`] when `[level − ι, level + ι]` is
    /// not inside `(0, 1)`.
    pub fn quantile(
        level: StorageBox<Rational>,
        comparison: QuantileComparison,
        threshold: StorageBox<Rational>,
        confidence: StatisticalConfidence,
        n: &Numbers<'_>,
    ) -> Result<Self, ClaimRefusal> {
        let verdict_bound = VerdictBound {
            form: ClaimForm::Quantile,
            comparison: match comparison {
                QuantileComparison::AtLeast => BoundComparison::GreaterOrEqual,
                QuantileComparison::AtMost => BoundComparison::LessOrEqual,
            },
            threshold: n.copy(&threshold)?,
            level: Some(n.copy(&level)?),
        };
        let (_, bound) = reduce_quantile(level, comparison, threshold);
        Self::checked(ClaimForm::Quantile, bound, confidence, verdict_bound, n)
    }

    fn checked(
        form: ClaimForm,
        bound: ClaimBound,
        confidence: StatisticalConfidence,
        verdict_bound: VerdictBound,
        n: &Numbers<'_>,
    ) -> Result<Self, ClaimRefusal> {
        let iota = confidence.indifference();
        if n.le(&n.sub(&bound.threshold, iota)?, &n.int(0)?)?
            || n.ge(&n.add(&bound.threshold, iota)?, &n.int(1)?)?
        {
            return Err(ClaimRefusal::NoIndifferenceRegion);
        }
        Ok(Self {
            form,
            bound,
            confidence,
            verdict_bound,
            timed: false,
            timed_horizon: None,
        })
    }

    /// The claim's own bound as a verdict states it (FR-410 `bound`).
    pub fn verdict_bound(&self) -> &VerdictBound {
        &self.verdict_bound
    }

    /// The claim's form.
    pub fn form(&self) -> ClaimForm {
        self.form
    }

    /// The bound the counts decide.
    pub fn bound(&self) -> &ClaimBound {
        &self.bound
    }

    /// The claim's `α`, `β` and `ι`.
    pub fn confidence(&self) -> &StatisticalConfidence {
        &self.confidence
    }

    /// The timed sample horizon, in the model's declared unit.
    pub fn timed_horizon(&self) -> Option<&filament_exact::Rational> {
        self.timed_horizon.as_ref()
    }

    /// Set the checked horizon retained for timed sample replay.
    pub(crate) fn set_timed_horizon(&mut self, timed_horizon: Option<filament_exact::Rational>) {
        self.timed_horizon = timed_horizon;
    }
}

/// The direction of a quantile claim: `quantile q of M <= c` or `>= c`.
#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
pub enum QuantileComparison {
    /// `quantile q of M <= c`.
    AtMost,
    /// `quantile q of M >= c`.
    AtLeast,
}

/// The event a quantile claim reduces to: `M <= c`, or `M < c` when
/// `strict` (ADR-024 PF-4).
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct MeasureEvent {
    /// Whether the event is `M < c` rather than `M <= c`.
    pub strict: bool,
    /// The threshold `c`.
    pub threshold: StorageBox<Rational>,
}

impl MeasureEvent {
    /// Whether the event holds on a sample with measure `value`; a
    /// censored sample exceeds every finite threshold, so it never holds.
    ///
    /// # Errors
    ///
    /// The kernel stop of the ordering; no verdict is read then.
    pub fn holds(&self, value: &MeasureValue, n: &Numbers<'_>) -> Result<bool, Stop> {
        match value {
            MeasureValue::Value(value) if self.strict => n.lt(value, &self.threshold),
            MeasureValue::Value(value) => n.le(value, &self.threshold),
            MeasureValue::Censored { .. } => Ok(false),
        }
    }
}

/// Reduce `quantile q of M <= c` to `Pr(M <= c | activated) >= q`, and
/// `quantile q of M >= c` to the strict `Pr(M < c | activated) < q`
/// (FR-189 "Per sample"; ADR-024 PF-4).
pub fn reduce_quantile(
    level: StorageBox<Rational>,
    comparison: QuantileComparison,
    threshold: StorageBox<Rational>,
) -> (MeasureEvent, ClaimBound) {
    match comparison {
        QuantileComparison::AtMost => (
            MeasureEvent {
                strict: false,
                threshold,
            },
            ClaimBound {
                comparison: Comparison::AtLeast,
                threshold: level,
            },
        ),
        QuantileComparison::AtLeast => (
            MeasureEvent {
                strict: true,
                threshold,
            },
            ClaimBound {
                comparison: Comparison::Below,
                threshold: level,
            },
        ),
    }
}

/// Whether statistical evidence can decide `claim` at all (ADR-024 SV-5,
/// ADR-028 XF-7): the refusal EN-4 gives at negotiation, before it draws a
/// sample, for a claim only exact evidence decides.
/// [`check_statistical`](super::check_statistical) runs it first, before it
/// reads the subject.
///
/// It refuses exactly the claims [`filament_checked::model::probabilistic::CheckedProbabilisticClaim::exact_only`]
/// marks. The cause is the first that applies: a claim under every scheduler,
/// then an exact-only form, then a claim that states no confidence
/// parameters.
///
/// # Errors
///
/// [`StatisticalRefusal::EveryScheduler`], [`StatisticalRefusal::ExactOnlyForm`]
/// or [`StatisticalRefusal::MissingConfidence`].
pub fn require_statistical(
    claim: fsl_semantics::source::ClaimRef<'_>,
) -> Result<(), StatisticalRefusal> {
    if !fsl_semantics::check::claim_exact_only(claim.claim()) {
        return Ok(());
    }
    Err(if *claim.scheduler() == ProbScheduler::Every {
        StatisticalRefusal::EveryScheduler
    } else if fsl_semantics::check::claim_exact_only_form(claim.claim()) {
        StatisticalRefusal::ExactOnlyForm
    } else {
        StatisticalRefusal::MissingConfidence
    })
}
