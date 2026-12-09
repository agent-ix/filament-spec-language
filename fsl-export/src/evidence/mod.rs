// SPDX-License-Identifier: AGPL-3.0-or-later
//! Producer-side validation of external evidence artifacts.

pub mod artifact;
mod lean;
pub mod tlc;

pub use lean::{check as check_lean_artifact, StructuralFault};
