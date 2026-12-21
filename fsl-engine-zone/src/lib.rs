// SPDX-License-Identifier: AGPL-3.0-or-later
#![cfg_attr(not(test), deny(unreachable_pub))]
#![forbid(unsafe_code)]

//! ADR-040 layer A2: native zone checking and task schedulability engines.

mod numbers;
pub mod schedulability;
pub mod task_admission;
pub mod tie_rule;
pub mod zone_check;

#[cfg(test)]
#[path = "../../fsl-analyze/tests/support/world.rs"]
pub(crate) mod shared_world;

#[cfg(test)]
#[path = "../../fsl-analyze/tests/support/timed_world.rs"]
pub(crate) mod timed_world;
