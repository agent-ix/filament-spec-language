// SPDX-License-Identifier: AGPL-3.0-or-later
//! Compatibility exports for the shared executor now owned by `fsl-plan`.

pub(crate) use fsl_plan::executor::{
    admit_live_frame, frame_occurrences, Executor as KernelState, Halt,
};

#[cfg(feature = "test-support")]
pub use fsl_plan::executor::take_integer_arithmetic_calls_for_test;
