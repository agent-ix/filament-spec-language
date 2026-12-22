// SPDX-License-Identifier: AGPL-3.0-or-later
use super::*;
use crate::check::check::{Signatures, Typer};
use crate::check::test_exact::{exact, scope_over, type_environment};
use crate::small_stack::on_small_stack;
use filament_semantic_value::checking::CheckingLimits;
use filament_semantic_value::location::{
    ExpressionLocation as Location, ExpressionOwner as Origin,
};
use fsl_forms::ExpressionBuilder;
use fsl_forms::{ClauseKind, IntegerLiteral};
use ix_trace_rs::trace;

/// The old recursive `integer_literal`.
fn integer_literal_recursive(expression: ExprRef<'_>) -> Option<Integer> {
    match expression.node() {
        ExprNode::Integer(value) => Some(
            value
                .to_integer(exact().bounds(), exact().storage())
                .expect("within the fixture limits"),
        ),
        ExprNode::Negate(operand) => integer_literal_recursive(expression.at(*operand))
            .map(|value| exact().neg(&value).expect("within the fixture limits")),
        _ => None,
    }
}

/// The checker's `integer_literal` over `expression`.
fn integer_literal(expression: ExprRef<'_>) -> Option<Integer> {
    let scope = scope_over(type_environment([], []));
    let signatures = Signatures::default();
    let mut nodes = 0;
    let typer = Typer::new(
        &scope,
        &signatures,
        CheckingLimits::default(),
        &mut nodes,
        ClauseKind::Body,
    );
    let location = Location::at(Origin::Expression, &[1]);
    typer
        .integer_literal(expression, &location)
        .expect("within the checking limits")
}

/// The literal spelled `value`.
fn literal(value: i64) -> IntegerLiteral {
    IntegerLiteral::from(value)
}

/// `count` negations over `leaf`.
fn negations(count: usize, leaf: ExprNode) -> Expression {
    let mut builder = ExpressionBuilder::new();
    let mut at = builder.push(leaf).expect("a leaf");
    for _ in 0..count {
        at = builder.push(ExprNode::Negate(at)).expect("a negation");
    }
    builder.build().expect("one root")
}

#[trace("TC-902", "FR-356-AC-11")]
#[test]
fn stack_safe_integer_literal_matches_recursive() {
    let mut some = 0;
    for count in 0..12 {
        for leaf in [
            ExprNode::Integer(literal(7)),
            ExprNode::Integer(literal(-3)),
            ExprNode::Boolean(true),
        ] {
            let tree = negations(count, leaf);
            let new = integer_literal(tree.root());
            assert_eq!(new, integer_literal_recursive(tree.root()), "{count}");
            some += usize::from(new.is_some());
        }
    }
    assert_eq!(some, 24);
}

#[trace("TC-902", "FR-356-AC-11")]
#[test]
fn stack_safe_integer_literal_deep() {
    on_small_stack(|| {
        let tree = negations(100_000, ExprNode::Integer(literal(5)));
        assert_eq!(integer_literal(tree.root()), Some(Integer::from(5_i64)));
        let tree = negations(100_001, ExprNode::Integer(literal(5)));
        assert_eq!(integer_literal(tree.root()), Some(Integer::from(-5_i64)));
    });
}
