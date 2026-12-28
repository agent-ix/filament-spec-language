// SPDX-License-Identifier: AGPL-3.0-or-later
//! Shared typed proof interfaces for ADR-005.
//!
//! The checked package and declaration owners supply typed inputs. The
//! shared program carries their semantic obligations into target-specific
//! planning and emission.

pub mod goal;
pub mod inventory;
pub mod law;
pub mod product;
pub mod rule;
pub mod shape;
pub mod term;
pub mod transport;
pub mod visit;

#[cfg(test)]
#[path = "../tests/support/mod.rs"]
mod test_support;
