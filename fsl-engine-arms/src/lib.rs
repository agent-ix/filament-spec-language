// SPDX-License-Identifier: AGPL-3.0-or-later
#![cfg_attr(not(test), deny(unreachable_pub))]
//! Value-validity and operation-contract producer arms at ADR-040 layer A2.
#![forbid(unsafe_code)]

pub mod contract_check;
pub mod value_check;
