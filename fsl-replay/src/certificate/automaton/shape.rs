// SPDX-License-Identifier: AGPL-3.0-or-later
//! Checker-owned temporal query shape admission (FR-315).

use filament_checked::model::temporal::{
    Activation, CheckedFormula, CheckedInterval, CheckedTemporalClause, FormulaNode, FormulaNodeId,
    TemporalProfile, UnaryTemporal,
};
use filament_semantic_value::bound::TemporalUpper;

pub(crate) use fsl_eval::automaton::BoundedKind;

pub(crate) fn bounded_shape(
    clause: &CheckedTemporalClause,
) -> Option<(BoundedKind, u64, FormulaNodeId)> {
    if !clause.profile().is_bounded() || !matches!(clause.activation(), Activation::Origin) {
        return None;
    }
    bounded_formula_shape(clause.formula())
}

/// The shape of a clause whose closure certificate this module keys: that of
/// [`bounded_shape`], the same operators on origin under the infinite-trace
/// profile (FR-125), and the same operators under `on each`, guarded or not,
/// under a step-measured bounded profile (FR-338 "Guarded `on each`
/// activation").
pub(crate) fn closure_shape(
    clause: &CheckedTemporalClause,
) -> Option<(BoundedKind, u64, FormulaNodeId)> {
    let profile = clause.profile();
    let admitted = match clause.activation() {
        Activation::Origin => profile.is_bounded() || profile == TemporalProfile::InfiniteTrace,
        Activation::Each { .. } => profile.is_bounded(),
    };
    if !admitted {
        return None;
    }
    bounded_formula_shape(clause.formula())
}

fn bounded_formula_shape(formula: &CheckedFormula) -> Option<(BoundedKind, u64, FormulaNodeId)> {
    let FormulaNode::Unary {
        operator,
        interval: Some(CheckedInterval::Steps(interval)),
        operand,
    } = formula.nodes().get(formula.root().index())?
    else {
        return None;
    };
    let kind = match operator {
        UnaryTemporal::Eventually => BoundedKind::Eventually,
        UnaryTemporal::Always => BoundedKind::Always,
        UnaryTemporal::Once | UnaryTemporal::Historically => return None,
    };
    let TemporalUpper::Finite(upper) = interval.upper() else {
        return None;
    };
    if interval.lower() != 0 {
        return None;
    }
    matches!(
        formula.nodes().get(operand.index()),
        Some(FormulaNode::Holds)
    )
    .then_some((kind, upper, *operand))
}

pub(crate) fn invariant_atom(clause: &CheckedTemporalClause) -> Option<FormulaNodeId> {
    let formula = clause.formula();
    let FormulaNode::Unary {
        operator: UnaryTemporal::Always,
        interval: None,
        operand,
    } = formula.nodes().get(formula.root().index())?
    else {
        return None;
    };
    matches!(
        formula.nodes().get(operand.index()),
        Some(FormulaNode::Holds)
    )
    .then_some(*operand)
}
