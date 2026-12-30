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
    FiniteInduction {
        rounds: u64,
        obligations: u64,
    },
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
    #[implements("FR-127-AC-22", "FR-951-AC-6")]
    fn serialize<S: serde::Serializer>(&self, serializer: S) -> Result<S::Ok, S::Error> {
        let wire: BasisWire<'_, &BTreeSet<BoundDimension>> = match self {
            Self::Checks { success_checks } => BasisWire::Checks {
                success_checks: *success_checks,
            },
            Self::Exhaustive => BasisWire::Exhaustive,
            Self::FiniteInduction {
                rounds,
                obligations,
            } => BasisWire::FiniteInduction {
                rounds: *rounds,
                obligations: *obligations,
            },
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
