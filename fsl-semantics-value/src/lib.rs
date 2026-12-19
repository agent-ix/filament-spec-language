// SPDX-License-Identifier: AGPL-3.0-or-later
#![deny(unreachable_pub)]
//! ADR-041 rank-0 semantic values and structural identities.

pub mod fault;
#[cfg(any(test, feature = "test-support"))]
pub mod test_context;
pub mod value;
