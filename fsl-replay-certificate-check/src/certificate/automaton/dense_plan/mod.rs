// SPDX-License-Identifier: AGPL-3.0-or-later
//! Checker-owned dense negation and divergent idle continuation analysis.

mod layout;
mod product;
mod steps;

use super::Letter;
use crate::certificate::plan::timed_regions::PlanZones;
