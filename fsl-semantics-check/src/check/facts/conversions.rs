// SPDX-License-Identifier: AGPL-3.0-or-later
//! Membership proofs for explicit numeric narrowing, separate from classification.
use super::{Definedness, End, Facts, Interval};
use crate::check::numeric_conversion::{classify, Class};
use crate::check::refusal::{Obligation, OperandText, SemanticCheckRefusal};
use filament_checked::node::{CheckedLiteral, NodeKind};
use filament_checked::CheckedNode;
use filament_exact::{
    ArithmeticOperator, DecimalType, Integer, IntegerInterval, NonZeroInteger, RationalDomain,
    RoundingMode, Value, ValueType,
};
use filament_semantic_value::declaration::admits_equality_conversion;
use filament_semantic_value::quantity::{UnitScope, UnitTable};
use fsl_foundation::walk::{fold, Entered, Fold, Kids};
use std::marker::PhantomData;

impl Definedness<'_> {
    pub(super) fn numeric_literal(&self, mut node: CheckedNode<'_>) -> Option<Value> {
        loop {
            match node.kind() {
                NodeKind::Literal(CheckedLiteral(
                    value @ (Value::Integer(_) | Value::Rational(_) | Value::Decimal(_)),
                )) => return Some(value.clone()),
                NodeKind::Local(slot) => return self.numeric_literals.get(slot).cloned(),
                NodeKind::ConvertScalar(_, operand) => node = node.at(*operand),
                NodeKind::Coerce(operand, _) => node = node.at(*operand),
                _ => return None,
            }
        }
    }

    pub(super) fn discharge_conversion(
        &self,
        node: CheckedNode<'_>,
        operand: CheckedNode<'_>,
        facts: &Facts,
    ) -> Result<(), SemanticCheckRefusal> {
        if !matches!(
            classify(operand.value_type(), node.value_type()),
            Some(Class::RangeNarrowing | Class::RationalNarrowing)
        ) {
            return Ok(());
        }
        // An integer guard refines the value interval, never the conversion class.
        let interval = self.interval(operand, facts);
        let proved = match (&interval.lower, &interval.upper) {
            (End::Finite(lower), End::Finite(upper)) => {
                IntegerInterval::new(lower.clone(), upper.clone())
                    .ok()
                    .map(ValueType::Int)
            }
            _ => None,
        };
        let literal = self.numeric_literal(operand);
        // Membership uses the exact converted value; the equality conversion
        // table conservatively bounds decimal numerator and denominator ranges.
        if let (Some(Value::Decimal(value)), ValueType::Rational(target)) =
            (&literal, node.value_type())
        {
            if target.contains(&value.representation().to_rational()) {
                return Ok(());
            }
        }
        if let (Some(Value::Decimal(value)), ValueType::Decimal(target)) =
            (&literal, node.value_type())
        {
            if target.contains(value) {
                return Ok(());
            }
        }
        // FR-093 "Explicit numeric narrowing": a decimal operand is proved by
        // the declared ranges of its typed operands under exact interval
        // arithmetic, never by the type the sum is written at.
        if let ValueType::Decimal(target) = node.value_type() {
            if DecimalBounds::of(operand).is_some_and(|bounds| bounds.within(target)) {
                return Ok(());
            }
        }
        let literal_type = literal.and_then(|value| match value {
            Value::Integer(value) => IntegerInterval::new(value.clone(), value)
                .ok()
                .map(ValueType::Int),
            Value::Rational(value) => {
                let numerator =
                    IntegerInterval::new(value.numerator().clone(), value.numerator().clone())
                        .ok()?;
                let denominator =
                    IntegerInterval::new(value.denominator().clone(), value.denominator().clone())
                        .ok()?;
                RationalDomain::new(numerator, denominator)
                    .ok()
                    .map(ValueType::Rational)
            }
            Value::Decimal(value) => {
                let value = value.normalized();
                if value.scale() == 0 {
                    return IntegerInterval::new(
                        value.coefficient().clone(),
                        value.coefficient().clone(),
                    )
                    .ok()
                    .map(ValueType::Int);
                }
                DecimalType::new(
                    value.coefficient().clone(),
                    value.coefficient().clone(),
                    u64::from(value.scale()),
                    u64::from(value.scale()),
                    filament_exact::RoundingMode::Exact,
                )
                .ok()
                .map(ValueType::Decimal)
            }
            _ => None,
        });
        let units = UnitTable::default();
        let units = UnitScope::new(&units);
        if literal_type
            .or(proved)
            .as_ref()
            .is_some_and(|source| admits_equality_conversion(source, node.value_type(), &units))
        {
            return Ok(());
        }
        if matches!(node.value_type(), ValueType::Rational(_)) {
            return Err(Self::refuse(node, Obligation::RationalRange));
        }
        let required = match node.value_type() {
            ValueType::Int(target) => Interval::of_domain(target),
            ValueType::Decimal(target) => decimal_hull(target),
            _ => Interval::unbounded(),
        };
        Err(Self::refuse(
            node,
            Obligation::Range {
                required: Box::new(required.proved()),
                proved: Box::new(interval.proved()),
                operand: OperandText::default(),
            },
        ))
    }
}

/// The integer interval spanning every value a `Decimal` target admits: its
/// coefficient bounds read at the smallest and the largest membership scale,
/// rounded outward.
fn decimal_hull(target: &DecimalType) -> Interval {
    let at = |scale: u32| {
        let power = Integer::power_of_ten(u64::from(scale));
        let divisor = NonZeroInteger::try_from(&power).ok()?;
        let lower = target.lower().div_mod_floor(divisor).0;
        let upper = target.upper().neg().div_mod_floor(divisor).0.neg();
        Some((lower, upper))
    };
    match (at(target.min_scale()), at(target.max_scale())) {
        (Some((low_a, high_a)), Some((low_b, high_b))) => Interval {
            lower: End::Finite(low_a.min(low_b)),
            upper: End::Finite(high_a.max(high_b)),
        },
        _ => Interval::unbounded(),
    }
}

/// An exact decimal value `numerator / 10^scale`, the endpoint of a
/// [`DecimalBounds`] interval.
#[derive(Clone)]
struct Scaled {
    numerator: Integer,
    scale: u32,
}

impl Scaled {
    /// This value and `other` over their larger common scale.
    fn aligned(&self, other: &Self) -> (Integer, Integer, u32) {
        let scale = self.scale.max(other.scale);
        let lift = |value: &Self| {
            value
                .numerator
                .mul(&Integer::power_of_ten(u64::from(scale - value.scale)))
        };
        (lift(self), lift(other), scale)
    }

    fn add(&self, other: &Self) -> Self {
        let (a, b, scale) = self.aligned(other);
        Self {
            numerator: a.add(&b),
            scale,
        }
    }

    fn sub(&self, other: &Self) -> Self {
        let (a, b, scale) = self.aligned(other);
        Self {
            numerator: a.sub(&b),
            scale,
        }
    }

    fn mul(&self, other: &Self) -> Self {
        Self {
            numerator: self.numerator.mul(&other.numerator),
            scale: self.scale.saturating_add(other.scale),
        }
    }

    fn at_least(&self, other: &Self) -> bool {
        let (a, b, _) = self.aligned(other);
        a >= b
    }
}

/// The exact value interval of a decimal-typed node: a literal is a point, a
/// `+`, `-` or `*` combines its operands' intervals exactly, and any other
/// node spans the values its declared `Decimal[..]` type admits.
struct DecimalBounds {
    lower: Scaled,
    upper: Scaled,
}

impl DecimalBounds {
    fn of(node: CheckedNode<'_>) -> Option<Self> {
        fold(&mut BoundsWalk(PhantomData), node).ok()
    }

    /// These bounds with the lower rounded down and the upper rounded up onto
    /// the grid of multiples of `10^-scale`.
    fn rounded_outward(self, scale: u32) -> Option<Self> {
        let onto_grid = |value: Scaled, up: bool| -> Option<Scaled> {
            if value.scale <= scale {
                return Some(value);
            }
            let power = Integer::power_of_ten(u64::from(value.scale - scale));
            let divisor = NonZeroInteger::try_from(&power).ok()?;
            let numerator = if up {
                value.numerator.neg().div_mod_floor(divisor).0.neg()
            } else {
                value.numerator.div_mod_floor(divisor).0
            };
            Some(Scaled { numerator, scale })
        };
        Some(Self {
            lower: onto_grid(self.lower, false)?,
            upper: onto_grid(self.upper, true)?,
        })
    }

    /// The values a declared `Decimal[..]` type admits: its coefficient
    /// bounds read at its smallest and its largest scale.
    fn declared(declared: &DecimalType) -> Self {
        let at = |coefficient: &Integer, scale: u32| Scaled {
            numerator: coefficient.clone(),
            scale,
        };
        let (min, max) = (declared.min_scale(), declared.max_scale());
        let lowers = [at(declared.lower(), min), at(declared.lower(), max)];
        let uppers = [at(declared.upper(), min), at(declared.upper(), max)];
        let [lower_a, lower_b] = lowers;
        let [upper_a, upper_b] = uppers;
        Self {
            lower: if lower_a.at_least(&lower_b) {
                lower_b
            } else {
                lower_a
            },
            upper: if upper_a.at_least(&upper_b) {
                upper_a
            } else {
                upper_b
            },
        }
    }

    /// Whether every value of this interval is a member of `target` at the
    /// target's smallest and its largest scale.
    fn within(&self, target: &DecimalType) -> bool {
        [target.min_scale(), target.max_scale()]
            .into_iter()
            .all(|scale| {
                let lower = Scaled {
                    numerator: target.lower().clone(),
                    scale,
                };
                let upper = Scaled {
                    numerator: target.upper().clone(),
                    scale,
                };
                self.lower.at_least(&lower) && upper.at_least(&self.upper)
            })
    }
}

/// [`DecimalBounds::of`] on the heap stack of [`fold`]: a `+ - *` node's
/// operands are entered left then right, and the first node with no exact
/// interval ends the walk (`None`), so the right operand of a failed left
/// is never read.
struct BoundsWalk<'n>(PhantomData<&'n ()>);

impl<'n> Fold for BoundsWalk<'n> {
    type Node = CheckedNode<'n>;
    /// The decimal operation node, whose operator and type `exit` reads.
    type Frame = CheckedNode<'n>;
    type Out = DecimalBounds;
    type Err = ();

    fn enter(
        &mut self,
        node: CheckedNode<'n>,
        kids: &mut Kids<'_, '_, CheckedNode<'n>>,
    ) -> Result<Entered<CheckedNode<'n>, DecimalBounds>, ()> {
        match node.kind() {
            NodeKind::Literal(CheckedLiteral(Value::Decimal(value))) => {
                let point = Scaled {
                    numerator: value.representation().coefficient().clone(),
                    scale: value.representation().scale(),
                };
                Ok(Entered::Done(DecimalBounds {
                    lower: point.clone(),
                    upper: point,
                }))
            }
            NodeKind::Decimal { left, right, .. } => {
                kids.push(node.at(*left));
                kids.push(node.at(*right));
                Ok(Entered::Open(node))
            }
            _ => match node.value_type() {
                ValueType::Decimal(declared) => {
                    Ok(Entered::Done(DecimalBounds::declared(declared)))
                }
                _ => Err(()),
            },
        }
    }

    fn exit(
        &mut self,
        node: CheckedNode<'n>,
        kids: &mut [DecimalBounds],
    ) -> Result<DecimalBounds, ()> {
        let NodeKind::Decimal { operator, .. } = node.kind() else {
            return Err(());
        };
        let [left, right] = kids else {
            return Err(());
        };
        let bounds = match operator {
            ArithmeticOperator::Add => DecimalBounds {
                lower: left.lower.add(&right.lower),
                upper: left.upper.add(&right.upper),
            },
            ArithmeticOperator::Subtract => DecimalBounds {
                lower: left.lower.sub(&right.upper),
                upper: left.upper.sub(&right.lower),
            },
            ArithmeticOperator::Multiply => {
                let corners = [
                    left.lower.mul(&right.lower),
                    left.lower.mul(&right.upper),
                    left.upper.mul(&right.lower),
                    left.upper.mul(&right.upper),
                ];
                let mut lower = corners[0].clone();
                let mut upper = corners[0].clone();
                for corner in &corners[1..] {
                    if lower.at_least(corner) {
                        lower = corner.clone();
                    }
                    if corner.at_least(&upper) {
                        upper = corner.clone();
                    }
                }
                DecimalBounds { lower, upper }
            }
            // A quotient has no exact decimal interval.
            ArithmeticOperator::Divide => return Err(()),
        };
        // A node whose own type rounds stores a grid value at its maximum
        // scale, which lies between the exact bounds rounded outward onto
        // that grid.
        match node.value_type() {
            ValueType::Decimal(own) if own.rounding() != RoundingMode::Exact => {
                bounds.rounded_outward(own.max_scale()).ok_or(())
            }
            _ => Ok(bounds),
        }
    }
}

#[cfg(test)]
mod stack_safe_tests {
    use super::*;
    use crate::check::source_facts::{BodyBuilder, NodeDraft, SourceFactsCell};
    use crate::small_stack::on_small_stack;
    use filament_checked::node::NodeId;
    use filament_checked::CheckedBody;
    use filament_semantic_value::location::{
        ExpressionLocation as Location, ExpressionOwner as Origin,
    };
    use ix_trace_rs::trace;

    fn node(kind: NodeKind<NodeId>, value_type: ValueType) -> NodeDraft {
        NodeDraft {
            kind,
            value_type,
            location: Location::root(Origin::Expression),
            equality_producer: None,
            field_population: None,
            equality_range_context: None,
            type_argument: None,
            binder_annotation: None,
        }
    }

    fn decimal_type(lower: i64, upper: i64, rounding: RoundingMode) -> DecimalType {
        DecimalType::new(Integer::from(lower), Integer::from(upper), 0, 2, rounding)
            .expect("a well-formed decimal type")
    }

    /// A tree of decimal nodes: a literal, a node of a declared `Decimal`
    /// type, a node of no decimal type, or an operation.
    #[derive(Clone, Debug)]
    enum Tree {
        Literal(i64, u32),
        Declared,
        NoInterval,
        Operation(ArithmeticOperator, RoundingMode, Box<Tree>, Box<Tree>),
    }

    fn build(tree: &Tree, body: &mut BodyBuilder) -> NodeDraft {
        match tree {
            Tree::Literal(coefficient, scale) => node(
                NodeKind::Literal(CheckedLiteral(Value::Decimal(
                    filament_exact::Decimal::new(Integer::from(*coefficient), *scale),
                ))),
                ValueType::Decimal(decimal_type(-9, 9, RoundingMode::Exact)),
            ),
            Tree::Declared => node(
                NodeKind::Literal(CheckedLiteral(Value::Integer(Integer::from(0_i64)))),
                ValueType::Decimal(decimal_type(-5, 7, RoundingMode::Exact)),
            ),
            Tree::NoInterval => node(
                NodeKind::Literal(CheckedLiteral(Value::Integer(Integer::from(0_i64)))),
                ValueType::Integer,
            ),
            Tree::Operation(operator, rounding, left, right) => {
                let left = build(left, body);
                let left = body.push(left);
                let right = build(right, body);
                let right = body.push(right);
                let target = decimal_type(-9, 9, *rounding);
                node(
                    NodeKind::Decimal {
                        operator: *operator,
                        left,
                        right,
                        target: target.clone(),
                    },
                    ValueType::Decimal(target),
                )
            }
        }
    }

    fn body_of(tree: &Tree) -> CheckedBody {
        let mut body = BodyBuilder::default();
        let root = build(tree, &mut body);
        body.finish(root, &SourceFactsCell::default())
    }

    /// The old recursive body of [`DecimalBounds::of`].
    fn of_recursive(node: CheckedNode<'_>) -> Option<DecimalBounds> {
        match node.kind() {
            NodeKind::Literal(CheckedLiteral(Value::Decimal(value))) => {
                let point = Scaled {
                    numerator: value.representation().coefficient().clone(),
                    scale: value.representation().scale(),
                };
                Some(DecimalBounds {
                    lower: point.clone(),
                    upper: point,
                })
            }
            NodeKind::Decimal {
                operator,
                left,
                right,
                ..
            } => {
                let (left, right) = (
                    of_recursive(node.at(*left))?,
                    of_recursive(node.at(*right))?,
                );
                let bounds = match operator {
                    ArithmeticOperator::Add => Some(DecimalBounds {
                        lower: left.lower.add(&right.lower),
                        upper: left.upper.add(&right.upper),
                    }),
                    ArithmeticOperator::Subtract => Some(DecimalBounds {
                        lower: left.lower.sub(&right.upper),
                        upper: left.upper.sub(&right.lower),
                    }),
                    ArithmeticOperator::Multiply => {
                        let corners = [
                            left.lower.mul(&right.lower),
                            left.lower.mul(&right.upper),
                            left.upper.mul(&right.lower),
                            left.upper.mul(&right.upper),
                        ];
                        let mut lower = corners[0].clone();
                        let mut upper = corners[0].clone();
                        for corner in &corners[1..] {
                            if lower.at_least(corner) {
                                lower = corner.clone();
                            }
                            if corner.at_least(&upper) {
                                upper = corner.clone();
                            }
                        }
                        Some(DecimalBounds { lower, upper })
                    }
                    // A quotient has no exact decimal interval.
                    ArithmeticOperator::Divide => None,
                }?;
                // A node whose own type rounds stores a grid value at its maximum
                // scale, which lies between the exact bounds rounded outward onto
                // that grid.
                Some(match node.value_type() {
                    ValueType::Decimal(own) if own.rounding() != RoundingMode::Exact => {
                        bounds.rounded_outward(own.max_scale())?
                    }
                    _ => bounds,
                })
            }
            _ => match node.value_type() {
                ValueType::Decimal(declared) => Some(DecimalBounds::declared(declared)),
                _ => None,
            },
        }
    }

    fn parts(bounds: Option<DecimalBounds>) -> Option<(Integer, u32, Integer, u32)> {
        bounds.map(|bounds| {
            (
                bounds.lower.numerator,
                bounds.lower.scale,
                bounds.upper.numerator,
                bounds.upper.scale,
            )
        })
    }

    fn trees(size: usize) -> Vec<Tree> {
        let mut found = vec![
            Tree::Literal(3, 0),
            Tree::Literal(-4, 1),
            Tree::Declared,
            Tree::NoInterval,
        ];
        if size == 0 {
            return found;
        }
        let smaller = trees(size - 1);
        for operator in [
            ArithmeticOperator::Add,
            ArithmeticOperator::Subtract,
            ArithmeticOperator::Multiply,
            ArithmeticOperator::Divide,
        ] {
            for rounding in [RoundingMode::Exact, RoundingMode::NearestEven] {
                for left in &smaller {
                    for right in &smaller {
                        found.push(Tree::Operation(
                            operator,
                            rounding,
                            Box::new(left.clone()),
                            Box::new(right.clone()),
                        ));
                    }
                }
            }
        }
        found
    }

    /// FR-356-AC-11: the walk of `DecimalBounds::of` returns what the
    /// recursive body returned on every tree of up to two nested operations
    /// over literals, a declared decimal, and a node with no interval, under
    /// each operator (a quotient and a node with no interval end the walk,
    /// the left one first) and each rounding.
    #[trace("FR-356-AC-11")]
    #[test]
    fn stack_safe_decimal_bounds_matches_recursive() {
        let (mut some, mut none) = (0_usize, 0_usize);
        for tree in trees(2) {
            let body = body_of(&tree);
            let walked = parts(DecimalBounds::of(body.root()));
            let recursed = parts(of_recursive(body.root()));
            assert_eq!(walked, recursed, "{tree:?}");
            if walked.is_some() {
                some += 1;
            } else {
                none += 1;
            }
        }
        assert!(some > 1_000 && none > 1_000, "{some} {none}");
    }

    /// FR-356-AC-11: a left-nested sum 100,000 operations deep is bounded on
    /// a 512 KiB stack.
    #[trace("FR-356-AC-11")]
    #[test]
    fn stack_safe_decimal_bounds_deep() {
        const DEPTH: i64 = 100_000;
        on_small_stack(|| {
            let target = decimal_type(-9, 9, RoundingMode::Exact);
            let literal = || {
                node(
                    NodeKind::Literal(CheckedLiteral(Value::Decimal(
                        filament_exact::Decimal::new(Integer::from(1_i64), 0),
                    ))),
                    ValueType::Decimal(target.clone()),
                )
            };
            let mut body = BodyBuilder::default();
            let mut sum = body.push(literal());
            for _ in 0..DEPTH {
                let one = body.push(literal());
                sum = body.push(node(
                    NodeKind::Decimal {
                        operator: ArithmeticOperator::Add,
                        left: sum,
                        right: one,
                        target: target.clone(),
                    },
                    ValueType::Decimal(target.clone()),
                ));
            }
            let body = body.finish_pushed(&SourceFactsCell::default());
            let bounds = DecimalBounds::of(body.root()).expect("a sum of literals is bounded");
            assert_eq!(bounds.lower.numerator, Integer::from(DEPTH + 1));
            assert_eq!(bounds.upper.numerator, Integer::from(DEPTH + 1));
        });
    }
}
