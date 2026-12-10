// SPDX-License-Identifier: AGPL-3.0-or-later
//! Compatibility names for the independent checked-package plan reader.
//!
//! Plan goal, objective, and policy evaluation lives in `fsl-replay`; this
//! module keeps the former analyzer paths available to existing callers.

pub use fsl_replay::plan_certificate::{
    CheckedPlanReader as SourcePlan, PlanReaderError as PlanSourceError,
};
