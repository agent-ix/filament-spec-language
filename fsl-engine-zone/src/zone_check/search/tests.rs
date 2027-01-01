// SPDX-License-Identifier: AGPL-3.0-or-later
//! Unit tests of the zone search.

use ix_trace_rs::trace;
use filament_exact::Cancel;
use fsl_eval::simulation::model::TimedSystem;
use num_bigint::BigInt;

use super::*;

/// FR-239-AC-18: a candidate that only covers a retained zone is not subsumed.
#[trace("FR-239-AC-18")]
#[test]
fn an_asymmetric_candidate_is_not_subsumed_by_the_reverse_coverage_relation() {
    let world = crate::timed_world::world(
        &crate::timed_world::document(&["x"], &[]),
        "profile tt = \"filament.temporal.timed/v1\";\n",
        &format!(
            "{}time invariant Bound when {{ true }} {{ self.x <= 2 ms }}\n",
            crate::timed_world::DENSE
        ),
    );
    let system = world.system();
    let setup = crate::zone_check::test_exec::bounds(Cancel::new());
    let setup_ctx = crate::zone_check::test_exec::context(&setup);
    let timed = TimedSystem::new(&system, "M", &setup_ctx).expect("a timed subject");
    let bounds = crate::zone_check::test_exec::bounds(Cancel::new());
    let mut ctx = crate::zone_check::test_exec::context(&bounds);
    let mut run = Run::new(
        &timed,
        Judged::SourceClosure,
        None,
        &[],
        ZoneCheckLimits::default(),
        false,
        &mut ctx,
    )
    .unwrap_or_else(|_| panic!("a zone run"));
    let Ok(Some(state)) = run.visit_starts(|_, _, state| Ok(Some(state.discrete().clone()))) else {
        panic!("one initial state")
    };

    let point = |x: i64| {
        let mut zone = Dbm::zero(2);
        zone.up();
        zone.constrain(1, 0, Bound::le(BigInt::from(x)))
            .expect("an upper clock bound");
        zone.constrain(0, 1, Bound::le(BigInt::from(-x)))
            .expect("a lower clock bound");
        zone
    };
    let retained = point(1);
    let candidate = point(0);
    assert!(retained
        .alu_covered_by(&candidate, &run.lower, &run.upper)
        .expect("matching dimensions"));
    assert!(!candidate
        .alu_covered_by(&retained, &run.lower, &run.upper)
        .expect("matching dimensions"));
    assert!(matches!(
        run.insert_at(state.clone(), 0, retained, Some(0), None),
        Ok(Inserted::New(0))
    ));
    assert!(matches!(
        run.insert_at(state, 0, candidate, Some(0), None),
        Ok(Inserted::New(1))
    ));
}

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
