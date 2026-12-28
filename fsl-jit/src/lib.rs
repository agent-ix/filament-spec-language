// SPDX-License-Identifier: AGPL-3.0-or-later
#![cfg_attr(not(test), deny(unreachable_pub))]
//! Cranelift backend for checked-entry evaluation. [`Jit`] follows ADR-029's
//! execution seam. The separate EN-1 model provider follows ADR-046 and
//! shares only the executable-memory owner.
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
