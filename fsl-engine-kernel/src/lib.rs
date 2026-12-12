// SPDX-License-Identifier: AGPL-3.0-or-later
#![cfg_attr(not(test), deny(unreachable_pub))]
//! Shared producer machinery at ADR-040 layer A0.
#![forbid(unsafe_code)]

pub mod analyze;
pub mod claim_family;
pub mod contract_check;
pub mod engine_kernel;
pub mod exact_probabilistic;
pub mod extent_failure;
pub mod instance_records;
pub mod model_check;
pub mod zone_check;

#[cfg(test)]
#[path = "../../fsl-analyze/tests/support/counter.rs"]
pub(crate) mod counter;
#[cfg(test)]
#[path = "../../fsl-analyze/tests/support/letters.rs"]
pub(crate) mod letters;
#[cfg(test)]
#[path = "../../fsl-analyze/tests/support/world.rs"]
pub(crate) mod shared_world;
#[cfg(test)]
#[path = "../../fsl-analyze/tests/support/units.rs"]
pub(crate) mod units;

#[cfg(test)]
use fsl_replay_base::limits::spine_limits::default_accounting as units_default_accounting;
