// SPDX-License-Identifier: AGPL-3.0-or-later
//! Producer-side validation of external evidence artifacts.

pub mod artifact;
mod binding;
mod derivation;
mod host;
mod lean;
pub mod outcome;
pub mod replay;
pub mod settle;
pub mod tlc;

pub use binding::validate_binding;
pub use derivation::{Assembled, InitialSnapshot, ReplayDerivation};
pub use host::run_with_host;
pub(crate) use lean::{check as check_lean_artifact, StructuralFault};
