// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-356-AC-9 (TC-902): the exact probabilistic route decides a
//! 100,000-deep input on a 512 KiB stack.

use filament_exact::{Rational, StorageBox};
use fsl_analyze::exact_probabilistic::{
    decide_bounded_event, ExactProbLimits, FhResult, MonitorVerdict, ProbEdge, ProbKey,
    ProbProduct, ProductAction, ProductKind,
};
use fsl_replay_base::test_support::{fixture_bounds, fixture_rational, fixture_storage, prelude::*};
use ix_trace_rs::trace;

const CHAIN: usize = 100_000;

fn ratio(numerator: i64, denominator: i64) -> Rational {
    fixture_rational(numerator, denominator)
}

fn key(id: usize) -> ProbKey {
    ProbKey {
        binding: None,
        activation_binding: None,
        model: id.to_le_bytes().to_vec(),
        monitor: None,
        accumulator: None,
        pending: None,
        certificate_state: None,
    }
}

/// A zero-time chain of [`CHAIN`] states, each with one action to the next,
/// into a one-state zero-time end component that may loop or leave to an
/// accepting state: the zero-time solver decides the chain depth first, one
/// level per chain state.
fn deep_zero_time_chain() -> ProbProduct {
    let component = CHAIN;
    let accept = CHAIN + 1;
    let count = CHAIN + 2;
    let mut product = ProbProduct {
        states: (0..count).map(key).collect(),
        kind: ProductKind::Mdp,
        edges: Vec::new(),
        initial: Vec::new(),
        decided: Vec::new(),
        labels: vec![Vec::new(); count],
        fairness_operations: Vec::new(),
        fairness: Vec::new(),
    };
    let ids = product.ids().collect::<Vec<_>>();
    let probability = crate::prob_world::number(fixture_rational(1, 1));
    let elapsed = crate::prob_world::number(fixture_rational(0, 1));
    let rewards = StorageBox::admitted(Vec::new(), fixture_bounds(), fixture_storage())
        .expect("the fixture empty reward list fits bounds");
    let edge = |from: usize, action: usize, to: usize| ProbEdge {
        from: ids[from],
        choice: ProductAction::PostState(Box::new(key(action))),
        action: None,
        draw: None,
        to: ids[to],
        probability: probability.clone(),
        elapsed: elapsed.clone(),
        rewards: rewards.clone(),
    };
    let mut edges: Vec<ProbEdge> = (0..CHAIN)
        .map(|state| edge(state, state, state + 1))
        .collect();
    edges.push(edge(component, component, component));
    edges.push(edge(component, accept, accept));
    product.edges = edges;
    product.initial.push((0, None, ids[0]));
    product.decided.push((ids[accept], MonitorVerdict::Accept));
    product
}

/// `decide_bounded_event` decides a 100,000-state zero-time chain into an
/// end component on a 512 KiB stack: every chain state reaches the accepting
/// state with probability 1 through the component's one exit.
#[trace("FR-356-AC-9", "TC-902")]
#[test]
fn a_deep_zero_time_chain_is_decided_on_a_small_stack() {
    let values = std::thread::Builder::new()
        .stack_size(512 * 1024)
        .spawn(|| {
            let product = deep_zero_time_chain();
            let result = decide_bounded_event(
                &product,
                &filament_checked::model::probabilistic::Bound::AtLeast(ratio(1, 2)),
                &ExactProbLimits::default(),
                &crate::prob_world::item_exec(&ExactProbLimits::default()),
            )
            .expect("the chain is decided");
            let FhResult::Exact { values, .. } = result else {
                panic!("a probability-1 chain stays exact");
            };
            values
        })
        .expect("the thread starts")
        .join()
        .expect("the decision does not overflow the stack");
    assert_eq!(values.len(), CHAIN + 2);
    let one = ratio(1, 1);
    assert!(values.iter().all(|value| value.as_ref() == &one));
}
