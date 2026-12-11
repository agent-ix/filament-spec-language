// SPDX-License-Identifier: AGPL-3.0-or-later
//! The probability document's ceilings, exhausted-setting names, timed route
//! and form, and workload refusal causes. The certificate reader, writer and
//! checker are in the parent module.

use crate::model_check::limits::{ExactProbLimits, ModelCheckLimit};
use filament_exact::Cancel;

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
    /// Create a checker meter using this document's scalar accounting ceilings.
    pub(crate) fn accounting_meter(&self, cancel: &Cancel) -> filament_exact::Meter {
        filament_exact::Meter::new(self.accounting).with_cancel(cancel.clone())
    }

    pub(in crate::probability_certificate::document) fn accounting_meter_in_scope(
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
