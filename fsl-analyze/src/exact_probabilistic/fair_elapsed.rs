// SPDX-License-Identifier: AGPL-3.0-or-later
//! Producer-owned admission and values for uniformly proper reset elapsed claims.

mod correspondence;
mod grid;
mod kernel;
mod proper;
mod solve;

use super::ProductRefusal;
use filament_exact::{Integer, Rational};

fn zero() -> Rational {
    Rational::from_integer(Integer::zero())
}
fn one() -> Rational {
    Rational::from_integer(Integer::one())
}
fn fault(invariant: &'static str) -> ProductRefusal {
    ProductRefusal::Internal(filament_semantic_value::catalog::InternalFault::new(
        "exact-probabilistic-fair-elapsed",
        invariant,
    ))
}
fn allocation_refusal() -> ProductRefusal {
    ProductRefusal::Expansion(fsl_eval::simulation::ExpansionStop {
        cause: filament_semantic_value::catalog::CatalogCode::new(
            "resource_exhausted",
            "allocation-failed",
        ),
        limit: None,
        allocation_requested: None,
    })
}
