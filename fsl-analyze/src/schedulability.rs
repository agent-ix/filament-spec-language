// SPDX-License-Identifier: AGPL-3.0-or-later
//! Facade for EN-7 schedulability analysis, implemented by `fsl-engine-zone`.

pub(crate) use fsl_engine_zone::schedulability::DEFAULT_MAX_DEMAND_POINTS;
pub use fsl_engine_zone::schedulability::{analyze, manifest, ScheduleLimits};
