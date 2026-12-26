// SPDX-License-Identifier: AGPL-3.0-or-later
//! Target-independent decisions for lowering checked FSL functions.

pub mod analysis;
mod calls;
mod coverage;

pub use calls::{CallGraph, CallKind};
pub use coverage::coverage;
