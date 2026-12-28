// SPDX-License-Identifier: AGPL-3.0-or-later
//! ADR-046's packed native CPU provider for EN-1.
//!
//! This crate owns model-specific Cranelift generation and has no dependency
//! on `fsl-jit` or the analyzer. EN-1 remains responsible for routing,
//! enumeration, settlement, and replay.

#[allow(unsafe_code)]
mod exec;
mod native_model;

pub use native_model::NativeModelCompiler;
