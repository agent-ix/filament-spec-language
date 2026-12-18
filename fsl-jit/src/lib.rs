// SPDX-License-Identifier: AGPL-3.0-or-later
#![cfg_attr(not(test), deny(unreachable_pub))]
//! Cranelift JIT backend adapted to the execution seam. Its published
//! FR-560 coverage includes Boolean and integer operations; Rational, Decimal,
//! and Text values and operations; record, tuple, collection, and reference
//! values; and the listed field, query, collection, and fold operations. The
//! exact supported cases are published by [`coverage`]. Checked entries
//! outside those forms, value types, or operations are listed unsupported.
//!
//! The backend translates the checked representation of a function
//! (`filament_checked::CheckedNode`) and nothing else: a [`Jit`] prepares
//! entries of a `CheckedPackage`. An entry with a construct outside
//! [`coverage`] is listed unsupported with FR-294's `Untranslatable` cause
//! and the interpreter runs it; the JIT never runs it and `execute` never
//! falls back (FR-296).
//!
//! Generated code reaches the kernel only through the shims of `exec`.
//! The crate denies unsafe code outside the isolated executable-memory module.

mod coverage;
#[allow(unsafe_code)]
mod exec;
mod invariant;
mod kernel;
mod prepared;
mod translate;

pub use coverage::coverage;
pub use prepared::{CallableEntry, Jit, PreparedJit};

#[cfg(feature = "test-support")]
#[doc(hidden)]
pub use exec::{
    begin_relocation_run_for_test, cancel_before_first_charge_for_test,
    finish_relocation_run_for_test, GeneratedBlockForTest, RelocationForTest, RelocationRunForTest,
    RelocationsForTest,
};

#[cfg(feature = "test-support")]
pub use kernel::take_integer_arithmetic_calls_for_test;
