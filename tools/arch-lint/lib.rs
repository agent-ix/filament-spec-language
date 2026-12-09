// SPDX-License-Identifier: AGPL-3.0-or-later
//! The part of `arch-lint` other workspace tools share: FR-059's ecosystem
//! repository classification and backend direction check ([`graph`]), and
//! the source walks arch-lint and `xtask` both run ([`walk`]).
#![forbid(unsafe_code)]

pub mod graph;
pub mod walk;

/// Canonical type ownership source guard.
pub mod canonical_types;
/// Checked-input source guard for stage crate boundaries.
pub mod checked_input;
/// Architecture-check diagnostic types.
pub mod error;
/// Evaluator checker-dependency source guard.
pub mod evaluator_imports;
/// Workspace source size ratchets.
pub mod function_size;
/// Resolved FSL import graph source guard.
pub mod import_graph;
/// Authoritative repository crate policy and its checker.
pub mod layering;
/// Production literal-limit source guard.
pub mod limit_literals;
/// Registry ambient-state source guard.
pub mod route_lint;
mod size_baseline;
pub mod size_ratchet;
/// String comparison edge source guard.
pub mod string_edge;
/// Typed production errors source guard.
pub mod string_errors;
/// Workspace requirement-citation integrity check.
pub mod trace_ids;
/// Shipped Rust source scanner used by workspace architecture guards.
pub mod typestate_scan;
/// Workspace paths shared by source guards.
pub mod workspace;
