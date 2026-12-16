// SPDX-License-Identifier: AGPL-3.0-or-later
//! Unit tests of the zone search.

use ix_trace_rs::trace;

use super::*;

/// FR-239-AC-14: the run-level ends are the symbolic-state,
/// symbolic-transition and zone-byte budgets, `max_clocks` and
/// cancellation; `max_automaton_states` ends its orbit only.
#[trace("FR-239-AC-13", "FR-239-AC-14")]
#[test]
fn only_the_shared_budgets_the_clock_bound_and_cancellation_end_the_run() {
    for run in [
        ZoneStop::LimitReached(ZoneCheckLimit::MaxSymbolicStates(1)),
        ZoneStop::LimitReached(ZoneCheckLimit::MaxSymbolicTransitions(1)),
        ZoneStop::LimitReached(ZoneCheckLimit::MaxZoneBytes(1)),
        ZoneStop::LimitReached(ZoneCheckLimit::MaxCheckWork(1)),
        ZoneStop::LimitReached(ZoneCheckLimit::MaxClocks(1)),
    ] {
        assert_eq!(zone_end(&run), End::Run { cancel: false }, "{run:?}");
    }
    assert_eq!(zone_end(&ZoneStop::Cancelled), End::Run { cancel: true });
    assert_eq!(
        zone_end(&ZoneStop::LimitReached(ZoneCheckLimit::MaxAutomatonStates(
            1
        ))),
        End::Instance
    );
}
