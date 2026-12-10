// SPDX-License-Identifier: AGPL-3.0-or-later
//! Producer-side validation of external evidence artifacts.

pub mod artifact;
mod derivation;
mod lean;
pub mod outcome;
pub mod replay;
pub mod settle;
pub mod tlc;

pub use derivation::{Assembled, InitialSnapshot, ReplayDerivation};
pub(crate) use lean::{check as check_lean_artifact, StructuralFault};
