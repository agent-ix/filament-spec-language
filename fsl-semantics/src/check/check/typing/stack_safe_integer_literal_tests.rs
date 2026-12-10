// SPDX-License-Identifier: AGPL-3.0-or-later
use super::*;
use crate::small_stack::on_small_stack;
use fsl_forms::ExpressionBuilder;
use ix_trace_rs::trace;

/// The old recursive `integer_literal`.
fn integer_literal_recursive(expression: ExprRef<'_>) -> Option<Integer> {
    match expression.node() {
        ExprNode::Integer(value) => Some(value.clone()),
        ExprNode::Negate(operand) => {
            integer_literal_recursive(expression.at(*operand)).map(|value| value.neg())
        }
        _ => None,
    }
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
            ExprNode::Integer(Integer::from(7_i64)),
            ExprNode::Integer(Integer::from(-3_i64)),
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
        let tree = negations(100_000, ExprNode::Integer(Integer::from(5_i64)));
        assert_eq!(integer_literal(tree.root()), Some(Integer::from(5_i64)));
        let tree = negations(100_001, ExprNode::Integer(Integer::from(5_i64)));
        assert_eq!(integer_literal(tree.root()), Some(Integer::from(-5_i64)));
    });
}
