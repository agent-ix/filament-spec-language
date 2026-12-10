// SPDX-License-Identifier: AGPL-3.0-or-later
//! Integration coverage for the extracted plan search family.

#[path = "../../../fsl-analyze/tests/support/world.rs"]
mod shared_world;
#[path = "../../../fsl-analyze/tests/support/counter.rs"]
#[allow(
    dead_code,
    reason = "the shared counter fixture serves several integration binaries; this plan binary uses only a subset"
)]
mod counter;
#[path = "../../../fsl-analyze/tests/support/letters.rs"]
mod letters;
mod model_world;
#[path = "../../../fsl-analyze/tests/support/units.rs"]
mod units;
mod plan_search;
