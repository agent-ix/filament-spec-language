// SPDX-License-Identifier: AGPL-3.0-or-later
//! Model-checking primitives shared by producer engines.

pub mod fair_summary;
pub mod fair_walk;
pub mod false_extension;
pub mod fingerprint;
pub mod graph;
pub mod instance_end;
pub mod product;
pub mod protocol_certificate;
pub mod reduce;
pub mod refinement_kernel;
pub mod refusal;
pub mod scc;
#[cfg(any(test, feature = "test-support"))]
pub mod scripted;
pub mod spill;
