// SPDX-License-Identifier: AGPL-3.0-or-later
#![cfg_attr(not(test), deny(unreachable_pub))]
//! Cranelift backends for checked-entry evaluation and the separate EN-1
//! packed native model provider. [`Jit`] follows ADR-029's execution seam;
//! [`NativeModelCompiler`] implements only the injected finite-model compiler
//! contract from `fsl-eval`. Neither backend changes engine settlement.
//!
//! Generated code reaches the kernel only through the shims of `exec`.
//! The crate denies unsafe code outside the isolated executable-memory module.

mod emit_plan;
#[allow(unsafe_code)]
mod exec;
mod invariant;
mod kernel;
mod native_model;
mod prepared;
mod shim;

pub use fsl_plan::coverage;
pub use native_model::NativeModelCompiler;
#[cfg(feature = "test-support")]
pub use prepared::CallCheckpoint;
pub use prepared::{CallableEntry, Jit, PreparedJit};

#[cfg(feature = "test-support")]
pub use kernel::take_integer_arithmetic_calls_for_test;
