// SPDX-License-Identifier: AGPL-3.0-or-later
//! The single proof-basis wire frame, shared by native and funded projections.

use super::*;
use crate::model_check::outcome::AppliedReduction;

#[derive(Serialize)]
#[serde(tag = "type", rename_all = "kebab-case")]
enum BasisWire<'a, E> {
    #[serde(rename = "bounded-proof")]
    Checks {
        #[serde(rename = "checks")]
        success_checks: u32,
    },
    Exhaustive,
    BoundedComplete {
        depth: u64,
    },
    ZoneCertified,
    ExactValue {
        value: &'a ExactRational,
        entries: &'a [ExactEntry],
        reductions: &'a [AppliedReduction],
    },
    ValueBounds {
        lower: &'a ExactRational,
        upper: &'a ExactBound,
        method: BoundsMethod,
        exploration: BoundsExploration,
        entries: &'a [ExactEntry],
        reductions: &'a [AppliedReduction],
    },
    Inductive {
        depth: u64,
    },
    FiniteInduction,
    ClosedForm {
        analysis: ClosedFormAnalysis,
    },
    BoundedSolver {
        method: SolverMethod,
        horizon: &'a SolverHorizon,
        jumps: u64,
        exhaustive: E,
    },
    InductiveSolver {
        method: SolverMethod,
    },
    #[serde(rename = "witnessed")]
    Witness {
        sources: &'a [WitnessSource],
    },
    Reduced {
        reductions: &'a [AppliedReduction],
    },
}

impl Serialize for ProofBasis {
    fn serialize<S: serde::Serializer>(&self, serializer: S) -> Result<S::Ok, S::Error> {
        let wire: BasisWire<'_, &BTreeSet<BoundDimension>> = match self {
            Self::Checks { success_checks } => BasisWire::Checks {
                success_checks: *success_checks,
            },
            Self::Exhaustive => BasisWire::Exhaustive,
            Self::BoundedComplete { depth } => BasisWire::BoundedComplete { depth: *depth },
            Self::ZoneCertified => BasisWire::ZoneCertified,
            Self::ExactValue {
                value,
                entries,
                reductions,
            } => BasisWire::ExactValue {
                value,
                entries,
                reductions,
            },
            Self::ValueBounds {
                lower,
                upper,
                method,
                exploration,
                entries,
                reductions,
            } => BasisWire::ValueBounds {
                lower,
                upper,
                method: *method,
                exploration: *exploration,
                entries,
                reductions,
            },
            Self::Inductive { depth } => BasisWire::Inductive { depth: *depth },
            Self::FiniteInduction => BasisWire::FiniteInduction,
            Self::ClosedForm { analysis } => BasisWire::ClosedForm {
                analysis: *analysis,
            },
            Self::BoundedSolver {
                method,
                horizon,
                jumps,
                exhaustive,
            } => BasisWire::BoundedSolver {
                method: *method,
                horizon,
                jumps: *jumps,
                exhaustive,
            },
            Self::InductiveSolver { method } => BasisWire::InductiveSolver { method: *method },
            Self::Witness { sources } => BasisWire::Witness { sources },
            Self::Reduced { reductions } => BasisWire::Reduced { reductions },
        };
        wire.serialize(serializer)
    }
}

/// The same canonical bounded-solver frame over admitted ordered dimensions.
#[doc(hidden)]
pub fn serialize_bounded_solver<S: serde::Serializer>(
    method: SolverMethod,
    horizon: &SolverHorizon,
    jumps: u64,
    exhaustive: &[BoundDimension],
    serializer: S,
) -> Result<S::Ok, S::Error> {
    BasisWire::BoundedSolver {
        method,
        horizon,
        jumps,
        exhaustive,
    }
    .serialize(serializer)
}

#[cfg(test)]
mod tests {
    use super::ProofBasis;
    use ix_trace_rs::trace;

    #[test]
    #[trace("FSpec-FR-520-AC-28")]
    fn native_finite_induction_has_a_closed_wire_basis() {
        assert_eq!(
            serde_json::to_value(ProofBasis::FiniteInduction).unwrap(),
            serde_json::json!({"type": "finite-induction"})
        );
        assert_eq!(
            serde_json::to_value(ProofBasis::Inductive { depth: 2 }).unwrap(),
            serde_json::json!({"type": "inductive", "depth": 2})
        );
    }
}
