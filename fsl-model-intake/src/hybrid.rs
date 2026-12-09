// SPDX-License-Identifier: AGPL-3.0-or-later
//! Source-form helpers used while lowering hybrid model declarations.

use filament_exact::Rational;
use fsl_forms::{BinaryOperator, ExprNode};
use ix_trace_rs::implements;

/// An exact source expression accepted by hybrid model intake.
pub type ExpressionForm = fsl_forms::ExpressionForm;
/// The hybrid source form accepted by the model intake boundary.
pub type HybridForm = fsl_forms::HybridForm;
/// The synthesis source form accepted by the model intake boundary.
pub type SynthesisForm = fsl_forms::SynthesisForm;

/// Read the exact value assigned to a named variable by a checked equality.
#[implements("FSpec-FR-819-AC-1")]
pub fn equality_value(expression: &ExpressionForm, variable: &str) -> Option<Rational> {
    fn find(root: fsl_forms::ExprRef<'_>, variable: &str) -> Option<Rational> {
        let ExprNode::Binary {
            operator,
            left,
            right,
        } = root.node()
        else {
            return None;
        };
        if *operator == BinaryOperator::And {
            return find(root.at(*left), variable).or_else(|| find(root.at(*right), variable));
        }
        if *operator != BinaryOperator::Equal {
            return None;
        }
        if expression_name(root.at(*left)) == Some(variable) {
            return exact_literal_ref(root.at(*right));
        }
        if expression_name(root.at(*right)) == Some(variable) {
            return exact_literal_ref(root.at(*left));
        }
        None
    }
    find(expression.expression.root(), variable)
}

/// Read the exact upper or lower bound on a named variable from a conjunction.
#[implements("FSpec-FR-819-AC-1")]
pub fn invariant_bound(
    expression: &ExpressionForm,
    variable: &str,
    upper: bool,
) -> Option<Rational> {
    fn find(root: fsl_forms::ExprRef<'_>, variable: &str, upper: bool) -> Option<Rational> {
        let ExprNode::Binary {
            operator,
            left,
            right,
        } = root.node()
        else {
            return None;
        };
        if *operator == BinaryOperator::And {
            return find(root.at(*left), variable, upper)
                .or_else(|| find(root.at(*right), variable, upper));
        }
        let accepted = if upper {
            matches!(operator, BinaryOperator::Less | BinaryOperator::LessOrEqual)
        } else {
            matches!(
                operator,
                BinaryOperator::Greater | BinaryOperator::GreaterOrEqual
            )
        };
        if !accepted || expression_name(root.at(*left)) != Some(variable) {
            return None;
        }
        exact_literal_ref(root.at(*right))
    }
    find(expression.expression.root(), variable, upper)
}

/// Read an exact rational literal, including unary negation.
#[implements("FSpec-FR-819-AC-1")]
pub fn exact_literal(expression: &ExpressionForm) -> Option<Rational> {
    exact_literal_ref(expression.expression.root())
}

fn exact_literal_ref(expression: fsl_forms::ExprRef<'_>) -> Option<Rational> {
    match expression.node() {
        ExprNode::Integer(value) => Some(Rational::from_integer(value.clone())),
        ExprNode::Rational(numerator, denominator) => {
            Rational::new(numerator.clone(), denominator.clone()).ok()
        }
        ExprNode::Negate(inner) => Some(exact_literal_ref(expression.at(*inner))?.neg()),
        _ => None,
    }
}

#[implements("FSpec-FR-819-AC-1")]
fn expression_name(expression: fsl_forms::ExprRef<'_>) -> Option<&str> {
    match expression.node() {
        ExprNode::Name(name) => Some(name.name.as_str()),
        _ => None,
    }
}
