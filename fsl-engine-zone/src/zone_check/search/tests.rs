// SPDX-License-Identifier: AGPL-3.0-or-later
//! Unit tests of the zone search.

use ix_trace_rs::trace;
use filament_exact::Cancel;
use fsl_eval::simulation::model::TimedSystem;
use num_bigint::BigInt;

use super::*;

/// FR-239-AC-16: coverage is directional. A candidate that covers a retained
/// zone is not itself covered unless the retained zone covers the candidate.
#[trace("FR-239-AC-16")]
#[test]
fn an_asymmetric_candidate_is_not_subsumed_by_the_reverse_coverage_relation() {
    let world = crate::timed_world::world(
        &crate::timed_world::document(&["x", "y"], &[]),
        "profile tt = \"filament.temporal.timed/v1\";\n",
        crate::timed_world::DENSE,
    );
    let system = world.system();
    let setup = crate::zone_check::test_exec::bounds(Cancel::new());
    let setup_ctx = crate::zone_check::test_exec::context(&setup);
    let timed = TimedSystem::new(&system, "M", &setup_ctx).expect("a timed subject");
    let bounds = crate::zone_check::test_exec::bounds(Cancel::new());
    let mut ctx = crate::zone_check::test_exec::context(&bounds);
    let mut run = Run::new(
        &timed,
        Judged::StateGraph,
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

    let point = |x: i64, y: i64| {
        let mut zone = Dbm::zero(3);
        zone.up();
        for (clock, value) in [(1, x), (2, y)] {
            zone.constrain(clock, 0, Bound::le(BigInt::from(value)))
                .expect("an upper clock bound");
            zone.constrain(0, clock, Bound::le(BigInt::from(-value)))
                .expect("a lower clock bound");
        }
        zone
    };
    let mut pair = None;
    for retained_x in 0..=8 {
        for retained_y in 0..=8 {
            let retained = point(retained_x, retained_y);
            for candidate_x in 0..=8 {
                for candidate_y in 0..=8 {
                    let candidate = point(candidate_x, candidate_y);
                    let candidate_is_covered_by_retained = candidate
                        .alu_covered_by(&retained, &run.lower, &run.upper)
                        .expect("matching dimensions");
                    let retained_is_covered_by_candidate = retained
                        .alu_covered_by(&candidate, &run.lower, &run.upper)
                        .expect("matching dimensions");
                    if retained_is_covered_by_candidate && !candidate_is_covered_by_retained {
                        pair = Some((retained.clone(), candidate));
                        break;
                    }
                }
                if pair.is_some() {
                    break;
                }
            }
            if pair.is_some() {
                break;
            }
        }
        if pair.is_some() {
            break;
        }
    }
    let (retained, candidate) = pair.expect("the aLU relation has an asymmetric pair");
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
