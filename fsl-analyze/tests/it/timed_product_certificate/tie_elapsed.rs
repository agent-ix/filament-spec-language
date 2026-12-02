// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-204-AC-40: under a workload every fired identity of one race outcome is
//! at the same elapsed time, so the measure clock a tied step starts is the
//! clock the later tied steps of that instant read.
//!
//! `arm` sets `inflight` and `land` sets `late`, each drawn at 1 ms, so the
//! two always tie at 1 ms and fire once in each order with probability `1/2`
//! under `Both`.

use ix_trace_rs::trace;

use super::{proved_value, ratio, settle, PROFILES};
use crate::timed_world::{self, World};

fn tied(claim: &str) -> World {
    let body = format!(
        "{}\
         pre Arm using v on M::Call::arm {{ not self.inflight }}\n\
         post Armed using v on M::Call::arm {{ self.inflight = true }}\n\
         pre Land using v on M::Call::land {{ not self.late }}\n\
         post Landed using v on M::Call::land {{ self.late = true }}\n\
         delay M::Call::arm ~ discrete {{ 1 ms: 1 }};\n\
         delay M::Call::land ~ discrete {{ 1 ms: 1 }};\n\
         workload Both on M {{ weight Call::arm = 1; weight Call::land = 1; }}\n\
         probabilistic Claim using ev on M over (c: M::Call) under Both on origin \
         {{ {claim} }}\n",
        timed_world::DENSE,
    );
    timed_world::world(
        &timed_world::document(&["x"], &[("arm", &["inflight"]), ("land", &["late"])]),
        PROFILES,
        &body,
    )
}

/// In the order `arm` then `land` the measure starts at `arm`'s position and
/// completes at `land`'s, both at 1 ms: elapsed 0. In the order `land` then
/// `arm` it starts and completes at `arm`'s position: elapsed 0. So
/// `elapsed <= 1 ms` holds on every run and the value is `1`, which the
/// independent checker accepts.
#[trace("FR-204-AC-40")]
#[test]
fn a_measure_started_inside_a_tie_keeps_its_clock_to_the_tie_end() {
    let world = tied(
        "probability >= 0.9 [ elapsed from holds(c.inflight) until holds(c.late) \
         within 4 ms <= 1 ms ]",
    );
    let record = settle(&world, "Claim");
    assert_eq!(proved_value(&record), ratio(1, 1), "{record:#?}");
}
