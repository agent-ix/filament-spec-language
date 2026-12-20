// SPDX-License-Identifier: AGPL-3.0-or-later
#![cfg_attr(not(test), deny(unreachable_pub))]
//! Runtime monitor engine at ADR-040 layer A1.
#![forbid(unsafe_code)]

mod exact;
pub mod monitor;
pub mod monitor_entries;
pub mod monitor_plan;
pub mod monitor_session;
