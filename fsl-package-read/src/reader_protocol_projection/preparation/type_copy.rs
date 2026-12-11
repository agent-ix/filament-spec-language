#![cfg_attr(not(feature = "test-support"), allow(unreachable_pub))]

// SPDX-License-Identifier: AGPL-3.0-or-later
//! The shared original native type-copy schedule, owned below both consumers.

pub(super) use fsl_foundation::budget::admit_effective_copy_work;
pub use fsl_foundation::budget::admit_exact_type_copy;
