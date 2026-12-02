// SPDX-License-Identifier: AGPL-3.0-or-later
//! Independent authentication of the bounded U0 fair elapsed profile.

mod correspondence;
mod interval;
mod kernel;
mod numeric;
mod product;
mod proper;

use crate::probability_certificate::document::ProbabilityDocumentError;
use filament_exact::{Integer, Rational};

fn zero() -> Rational {
    Rational::from_integer(Integer::from(0_u64))
}

fn one() -> Rational {
    Rational::from_integer(Integer::from(1_u64))
}

fn outside() -> ProbabilityDocumentError {
    ProbabilityDocumentError::Build(Box::new(crate::ExactProbBuildIssue::RegionNotBuilt(
        fsl_eval::simulation::model::RegionCause::Fairness,
    )))
}
