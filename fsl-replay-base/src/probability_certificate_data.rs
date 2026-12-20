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
#[derive(Debug, Eq, PartialEq)]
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
#[derive(Debug, Eq, PartialEq)]
pub struct ExactProbabilityCertificate {
    /// One value for every state in the checker-owned graph, in key order.
    pub values: Vec<ExactProbabilityValue>,
}

impl ExactProbabilityCertificate {
    /// A copy of the certificate under the caller's bounds and storage:
    /// each list is reserved before it grows and each value is copied as an
    /// admitted kernel value.
    ///
    /// # Errors
    /// The kernel stop of a copied value or of a list's allocation.
    pub fn checked_copy(
        &self,
        bounds: &filament_exact::Bounds,
        storage: &filament_exact::StorageBudget,
    ) -> Result<Self, filament_exact::Stop> {
        let mut values = Vec::new();
        reserve(&mut values, self.values.len())?;
        for entry in &self.values {
            bounds.poll()?;
            let bytes = entry.state.as_bytes();
            let mut key = Vec::new();
            reserve(&mut key, bytes.len())?;
            key.extend_from_slice(bytes);
            values.push(ExactProbabilityValue {
                state: ProbabilityProductKey::from_canonical_bytes(key),
                value: entry.value.checked_copy(bounds, storage)?,
            });
        }
        Ok(Self { values })
    }
}

/// Reserve `extra` more entries of `values` before it grows.
fn reserve<T>(values: &mut Vec<T>, extra: usize) -> Result<(), filament_exact::Stop> {
    values.try_reserve_exact(extra).map_err(|_| {
        filament_exact::Stop::Physical(filament_exact::PhysicalStop::Allocation {
            requested_bytes: extra.saturating_mul(std::mem::size_of::<T>()),
        })
    })
}
