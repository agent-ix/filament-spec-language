// SPDX-License-Identifier: AGPL-3.0-or-later
//! Source-form helpers used while lowering hybrid model declarations.

use filament_exact::{
    evaluate_integer_arithmetic, Bounds, Integer, IntegerArithmetic, Outcome, Rational, Stop,
    StorageBudget,
};
use fsl_forms::{BinaryOperator, ExprNode};
use ix_trace_rs::implements;

/// An exact source expression accepted by hybrid model intake.
pub type ExpressionForm = fsl_forms::ExpressionForm;
/// The hybrid source form accepted by the model intake boundary.
pub type HybridForm = fsl_forms::HybridForm;
/// The synthesis source form accepted by the model intake boundary.
pub type SynthesisForm = fsl_forms::SynthesisForm;

/// The caller's bounds and live storage owner for the exact literals a
/// hybrid expression is read into.
#[derive(Clone, Copy)]
pub struct LiteralLimits<'a> {
    /// The caller's value limits and cancellation handle.
    pub bounds: &'a Bounds,
    /// The caller's live storage owner.
    pub storage: &'a StorageBudget,
}

/// Read the exact value assigned to a named variable by a checked equality.
///
/// # Errors
///
/// The caller's stop while a literal is read; an expression that is not a
/// recognised equality is `Ok(None)`.
#[implements("FSpec-FR-819-AC-1")]
pub fn equality_value(
    expression: &ExpressionForm,
    variable: &str,
    limits: LiteralLimits<'_>,
) -> Result<Option<Rational>, Stop> {
    fn find(
        root: fsl_forms::ExprRef<'_>,
        variable: &str,
        limits: LiteralLimits<'_>,
    ) -> Result<Option<Rational>, Stop> {
        limits.bounds.poll()?;
        let ExprNode::Binary {
            operator,
            left,
            right,
        } = root.node()
        else {
            return Ok(None);
        };
        if *operator == BinaryOperator::And {
            return match find(root.at(*left), variable, limits)? {
                Some(found) => Ok(Some(found)),
                None => find(root.at(*right), variable, limits),
            };
        }
        if *operator != BinaryOperator::Equal {
            return Ok(None);
        }
        if expression_name(root.at(*left)) == Some(variable) {
            return exact_literal_ref(root.at(*right), limits);
        }
        if expression_name(root.at(*right)) == Some(variable) {
            return exact_literal_ref(root.at(*left), limits);
        }
        Ok(None)
    }
    find(expression.expression.root(), variable, limits)
}

/// Read the exact upper or lower bound on a named variable from a conjunction.
///
/// # Errors
///
/// The caller's stop while a literal is read.
#[implements("FSpec-FR-819-AC-1")]
pub fn invariant_bound(
    expression: &ExpressionForm,
    variable: &str,
    upper: bool,
    limits: LiteralLimits<'_>,
) -> Result<Option<Rational>, Stop> {
    fn find(
        root: fsl_forms::ExprRef<'_>,
        variable: &str,
        upper: bool,
        limits: LiteralLimits<'_>,
    ) -> Result<Option<Rational>, Stop> {
        limits.bounds.poll()?;
        let ExprNode::Binary {
            operator,
            left,
            right,
        } = root.node()
        else {
            return Ok(None);
        };
        if *operator == BinaryOperator::And {
            return match find(root.at(*left), variable, upper, limits)? {
                Some(found) => Ok(Some(found)),
                None => find(root.at(*right), variable, upper, limits),
            };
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
            return Ok(None);
        }
        exact_literal_ref(root.at(*right), limits)
    }
    find(expression.expression.root(), variable, upper, limits)
}

/// Read an exact rational literal, including unary negation.
///
/// # Errors
///
/// The caller's stop while the literal is read.
#[implements("FSpec-FR-819-AC-1")]
pub fn exact_literal(
    expression: &ExpressionForm,
    limits: LiteralLimits<'_>,
) -> Result<Option<Rational>, Stop> {
    exact_literal_ref(expression.expression.root(), limits)
}

/// A construction the operands refuse (a zero denominator) is no literal;
/// every other stop is the caller's.
fn literal_or_none(read: Result<Rational, Stop>) -> Result<Option<Rational>, Stop> {
    match read {
        Ok(value) => Ok(Some(value)),
        Err(Stop::Semantic(_)) => Ok(None),
        Err(stop) => Err(stop),
    }
}

fn exact_literal_ref(
    expression: fsl_forms::ExprRef<'_>,
    limits: LiteralLimits<'_>,
) -> Result<Option<Rational>, Stop> {
    let LiteralLimits { bounds, storage } = limits;
    bounds.poll()?;
    match expression.node() {
        ExprNode::Integer(value) => {
            let numerator = value.to_integer(bounds, storage)?;
            literal_or_none(Rational::from_parts(
                &numerator,
                &Integer::one(),
                bounds,
                storage,
            ))
        }
        ExprNode::Rational(numerator, denominator) => {
            let numerator = numerator.to_integer(bounds, storage)?;
            let denominator = denominator.to_integer(bounds, storage)?;
            literal_or_none(Rational::from_parts(
                &numerator,
                &denominator,
                bounds,
                storage,
            ))
        }
        ExprNode::Negate(inner) => {
            let Some(inner) = exact_literal_ref(expression.at(*inner), limits)? else {
                return Ok(None);
            };
            let negated = match evaluate_integer_arithmetic(
                IntegerArithmetic::Negate(inner.numerator()),
                None,
                bounds,
                storage,
            ) {
                Outcome::Completed(value) => value,
                Outcome::Stopped(stop) => return Err(stop),
            };
            literal_or_none(Rational::from_parts(
                &negated,
                inner.denominator(),
                bounds,
                storage,
            ))
        }
        _ => Ok(None),
    }
}

#[implements("FSpec-FR-819-AC-1")]
fn expression_name(expression: fsl_forms::ExprRef<'_>) -> Option<&str> {
    match expression.node() {
        ExprNode::Name(name) => Some(name.name.as_str()),
        _ => None,
    }
}
