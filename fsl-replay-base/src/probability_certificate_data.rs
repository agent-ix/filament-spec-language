// SPDX-License-Identifier: AGPL-3.0-or-later
//! Plain exact-probability certificate data shared by producers and checkers.

use crate::product_action::ProbabilityProductKey;
use filament_exact::Rational;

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
