// SPDX-License-Identifier: AGPL-3.0-or-later
//! The part of `arch-lint` other workspace tools share: FR-059's ecosystem
//! repository classification and backend direction check ([`graph`]), and
//! the source walks arch-lint and `xtask` both run ([`walk`]).
#![forbid(unsafe_code)]

pub mod graph;
pub mod walk;

/// Architecture-check diagnostic types.
pub mod error;
/// Workspace source size ratchets.
pub mod function_size;
/// Authoritative repository crate policy and its checker.
pub mod layering;
/// Registry ambient-state source guard.
pub mod route_lint;
mod size_baseline;
pub mod size_ratchet;
/// Workspace requirement-citation integrity check.
pub mod trace_ids;
