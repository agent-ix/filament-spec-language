// SPDX-License-Identifier: AGPL-3.0-or-later
#![cfg_attr(not(test), deny(unreachable_pub))]

//! `fsl-engine-plan`: ADR-040 layer A2's FR-650 plan search engine.
//!
//! The producer searches native states, writes plan certificates and hands
//! them to the independent checker in `fsl-replay-certificate-check`, which the
//! caller binds through `plan_search::CheckedPackagePlanCertificateChecker`.

#![forbid(unsafe_code)]

pub mod plan_search;
pub mod plan_source;
mod copy;
mod route;
