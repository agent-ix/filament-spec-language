// SPDX-License-Identifier: AGPL-3.0-or-later
//! Checked formula construction exercised through the public timed automata.

use std::collections::{BTreeMap, BTreeSet};

use filament_checked::construct::{checked_formula, checked_temporal_clause, temporal_claim};
use filament_checked::model::temporal::{
    Activation, CaptureSite, CheckedFormula, CheckedInterval, FormulaNode, FormulaNodeId,
    TemporalProfile, UnaryTemporal,
};
use filament_exact::{Integer, NodeKey, PathSegment, Rational, ValueType};
use filament_semantic_value::bound::TimedInterval;
use fsl_eval::automaton::{Letter, Read, TimedClaim, WindowClaim};
use fsl_eval::temporal::AtomReading;
use ix_trace_rs::trace;

fn rational(value: i64) -> Rational {
    Rational::from_integer(Integer::from(value))
}

fn checked_formula_with_timed_eventually() -> CheckedFormula {
    let holds = FormulaNodeId::from_arena_index(0);
    let root = FormulaNodeId::from_arena_index(1);
    checked_formula(
        vec![
            FormulaNode::Holds,
            FormulaNode::Unary {
                operator: UnaryTemporal::Eventually,
                interval: Some(CheckedInterval::Timed(
                    TimedInterval::new(rational(0), true, rational(2), true)
                        .expect("bounded interval"),
                )),
                operand: holds,
            },
        ],
        root,
    )
}

fn timed_clause(
    formula: CheckedFormula,
) -> filament_checked::model::temporal::CheckedTemporalClause {
    let binding = NodeKey::new(
        "timed-automaton-checked-formulas",
        vec![PathSegment::Text("clock".to_owned())],
        0,
    )
    .expect("a node key");
    checked_temporal_clause(
        "checked-formula".to_owned(),
        TemporalProfile::Timed,
        ("c".to_owned(), ValueType::Boolean),
        "clock".to_owned(),
        binding,
        None,
        formula,
        Activation::Origin,
        None,
        Vec::new(),
        Vec::new(),
        Vec::new(),
        temporal_claim(BTreeMap::new(), true, Vec::new(), BTreeSet::new(), false),
        CaptureSite::Never,
        Default::default(),
        None,
        true,
    )
}

#[trace("FR-356-AC-11", "TC-902")]
#[test]
fn timed_window_reads_a_checked_formula() {
    let formula = checked_formula_with_timed_eventually();
    let mut claim = WindowClaim::new(&formula, 1, None, 64).expect("a supported window");
    let read = claim.initial(&mut |_, _| Ok(AtomReading::True));
    assert!(!matches!(read, Read::Fault(_)));
    assert!(claim.state_count() > 0);
}

#[trace("FR-356-AC-11", "TC-902")]
#[test]
fn timed_claim_reads_a_checked_formula() {
    let clause = timed_clause(checked_formula_with_timed_eventually());
    let mut claim = TimedClaim::new(&clause, 64).expect("a supported timed claim");
    let initial = claim.initial().expect("the initial state");
    let edges = claim
        .successors(initial, Letter::from_bits(1))
        .expect("the initial state has successors");
    assert!(!edges.is_empty());
}
