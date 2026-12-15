// SPDX-License-Identifier: AGPL-3.0-or-later
//! Shared architecture checks for `arch-lint`, `xtask`, and other repository
//! tools, including FR-059's ecosystem graph ([`graph`]), source walks
//! ([`walk`]), and workspace size ratchets ([`size_ratchet`]).
#![forbid(unsafe_code)]

pub mod graph;
pub mod walk;

/// Canonical type ownership source guard.
pub mod canonical_types;
/// Checked-input source guard for stage crate boundaries.
pub mod checked_input;
/// FR-060-AC-13: the checker names no wire type.
pub mod checker_wire_imports;
/// Per-crate ratchet for debug text embedded in messages.
pub mod debug_text;
/// Per-package default-feature library compile guard.
pub mod default_feature_lib;
/// Per-crate ratchet for ignored `map_err` sources.
pub mod discarded_error_ratchet;
/// Duplicate production `*Limits` type name guard.
pub mod duplicate_limits;
/// Architecture-check diagnostic types.
pub mod error;
/// Evaluator checker-dependency source guard.
pub mod evaluator_imports;
/// Expiry dates of guard allowances.
mod expiry;
/// Workspace source size ratchets.
pub mod function_size;
/// Resolved FSL import graph source guard.
pub mod import_graph;
/// Authoritative repository crate policy and its checker.
pub mod layering;
/// Production literal-limit source guard.
pub mod limit_literals;
/// Shrink-only unused-public-item inventory.
pub mod public_surface;
/// Read-refusal shape and exhaustive-match source guard.
pub mod read_errors;
/// Which module defines the item a path reaches.
pub mod reexports;
/// Registry ambient-state source guard.
pub mod route_lint;
mod size_baseline;
pub mod size_ratchet;
/// String comparison edge source guard.
pub mod string_edge;
/// Typed production errors source guard.
pub mod string_errors;
/// Integration test binary size limit and root test module reasons.
pub mod test_binary_size;
/// Closed fixed-scenario test-support item contract for crate splits.
pub mod test_support_items;
/// Workspace requirement-citation integrity check.
pub mod trace_ids;
/// Shipped Rust source scanner used by workspace architecture guards.
pub mod typestate_scan;
/// ADR-039 guards on items widened for a crate split.
pub mod widened_items;
/// Workspace paths shared by source guards.
pub mod workspace;
