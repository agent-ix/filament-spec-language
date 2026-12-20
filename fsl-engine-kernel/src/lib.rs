// SPDX-License-Identifier: AGPL-3.0-or-later
#![cfg_attr(not(test), deny(unreachable_pub))]
//! Shared producer machinery at ADR-040 layer A0.
#![forbid(unsafe_code)]

pub mod analyze;
pub mod claim_family;
pub mod contract_selection;
pub mod engine_kernel;
pub mod exact_probabilistic;
pub mod extent_failure;
pub mod instance_records;
pub mod model_check;
pub mod zone_check;

#[cfg(test)]
pub(crate) mod test_route;
