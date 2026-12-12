// SPDX-License-Identifier: AGPL-3.0-or-later
//! Hand-computed graph and guard controls for the checker automaton.

use super::gba::GbaBuilder;
use super::letter::{Atom, CheckerGuard, Guard, Letter};
use super::{AutomatonError, Monitor, StateId};
use ix_trace_rs::trace;

#[test]
#[trace("FR-315-AC-5")]
fn checker_monitor_drops_a_dead_end_and_rejects_only_when_no_run_remains() {
    let bit = Atom::new(0).unwrap();
    let mut graph = GbaBuilder::new();
    let live = graph.add_state();
    let dead_end = graph.add_state();
    graph
        .add_transition(
            StateId(0),
            Guard::checker_always().checker_requiring(bit),
            live,
        )
        .unwrap();
    graph
        .add_transition(StateId(0), Guard::checker_always(), dead_end)
        .unwrap();
    graph
        .add_transition(live, Guard::checker_always().checker_requiring(bit), live)
        .unwrap();
    let mut monitor = Monitor::bad_prefix(graph.build(), 3).unwrap();
    let initial = monitor.initial().unwrap();
    assert!(!monitor.is_rejecting(initial).unwrap());
    let accepted = monitor.step(initial, Letter::from_bits(1)).unwrap();
    assert!(!monitor.is_rejecting(accepted).unwrap());
    let rejected = monitor.step(accepted, Letter::from_bits(0)).unwrap();
    assert!(monitor.is_rejecting(rejected).unwrap());
    assert_eq!(
        monitor.step(rejected, Letter::from_bits(1)).unwrap(),
        rejected
    );
}

#[test]
#[trace("FR-315-AC-45")]
fn checker_monitor_reports_the_first_state_above_its_bound() {
    let mut graph = GbaBuilder::new();
    graph
        .add_transition(StateId(0), Guard::checker_always(), StateId(0))
        .unwrap();
    let mut monitor = Monitor::bad_prefix(graph.build(), 0).unwrap();
    assert_eq!(
        monitor.initial(),
        Err(AutomatonError::StateLimit { limit: 0 })
    );
}

#[test]
#[trace("FR-315-AC-5")]
fn checker_guards_compute_conjunction_coverage_and_literal_complement() {
    let a = Atom::new(0).unwrap();
    let b = Atom::new(1).unwrap();
    let positive = Guard::checker_always().checker_requiring(a);
    let negative = Guard::checker_always().checker_forbidding(b);
    let joined = positive.checker_conjoined(negative);
    assert!(positive.checker_covers(joined));
    assert!(!joined.checker_covers(positive));
    let complement: Vec<_> = joined.checker_negated_literals().collect();
    for bits in 0..4 {
        let letter = Letter::from_bits(bits);
        assert_eq!(joined.checker_admits(letter), bits == 1);
        assert_eq!(
            complement.iter().any(|guard| guard.checker_admits(letter)),
            bits != 1
        );
    }
    assert!(!joined.checker_requiring(b).checker_is_satisfiable());
}
