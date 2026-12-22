// SPDX-License-Identifier: AGPL-3.0-or-later
//! Membership proofs for explicit numeric narrowing, separate from classification.
use super::{Definedness, End, Facts, Interval, Stop};
use crate::check::exact_ops::Exact;
use crate::check::numeric_conversion::{classify, Class};
use crate::check::refusal::{Obligation, OperandText, SemanticCheckRefusal};
use filament_checked::node::{CheckedLiteral, NodeKind};
use filament_checked::CheckedNode;
use filament_exact::{
    ArithmeticOperator, DecimalType, DivisionProfile, Integer, RationalDomain, RoundingMode, Value,
    ValueType,
};
use filament_semantic_value::declaration::admits_equality_conversion;
use filament_semantic_value::quantity::{UnitScope, UnitTable};
use fsl_foundation::walk::{fold, Entered, Fold, Kids};
use std::marker::PhantomData;

impl Definedness<'_> {
    pub(super) fn numeric_literal(&self, mut node: CheckedNode<'_>) -> Option<Value> {
        let copy = |value: &Value| {
            self.latch
                .ok(value.checked_copy(self.exact.bounds(), self.exact.storage()))
        };
        loop {
            match node.kind() {
                NodeKind::Literal(CheckedLiteral(
                    value @ (Value::Integer(_) | Value::Rational(_) | Value::Decimal(_)),
                )) => return copy(value),
                NodeKind::Local(slot) => return self.numeric_literals.get(slot).and_then(copy),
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
        let exact = self.exact;
        if !matches!(
            Self::completed(
                node,
                classify(operand.value_type(), node.value_type(), exact)
            )?,
            Some(Class::RangeNarrowing | Class::RationalNarrowing)
        ) {
            return Ok(());
        }
        // An integer guard refines the value interval, never the conversion class.
        let interval = self.interval(operand, facts);
        let proved = match (&interval.lower, &interval.upper) {
            (End::Finite(lower), End::Finite(upper)) if lower <= upper => {
                let domain = exact
                    .copy(lower)
                    .and_then(|lower| exact.interval(lower, exact.copy(upper)?));
                Some(ValueType::Int(Self::completed(node, domain)?))
            }
            _ => None,
        };
        let literal = self.numeric_literal(operand);
        // Membership uses the exact converted value; the equality conversion
        // table conservatively bounds decimal numerator and denominator ranges.
        if let (Some(Value::Decimal(value)), ValueType::Rational(target)) =
            (&literal, node.value_type())
        {
            let held = value
                .representation()
                .to_rational(exact.bounds(), exact.storage())
                .and_then(|value| exact.contains_rational(target, &value));
            if Self::completed(node, held)? {
                return Ok(());
            }
        }
        if let (Some(Value::Decimal(value)), ValueType::Decimal(target)) =
            (&literal, node.value_type())
        {
            if Self::completed(
                node,
                target.try_contains(value, exact.bounds(), exact.storage()),
            )? {
                return Ok(());
            }
        }
        // FR-093 "Explicit numeric narrowing": a decimal operand is proved by
        // the declared ranges of its typed operands under exact interval
        // arithmetic, never by the type the sum is written at.
        if let ValueType::Decimal(target) = node.value_type() {
            let within = DecimalBounds::of(operand, exact).and_then(|bounds| match bounds {
                Some(bounds) => bounds.within(target, exact),
                None => Ok(false),
            });
            if Self::completed(node, within)? {
                return Ok(());
            }
        }
        let literal_type = match literal {
            Some(value) => Self::completed(node, literal_type(value, exact))?,
            None => None,
        };
        let units = UnitTable::default();
        let units = UnitScope::new(&units);
        if let Some(source) = literal_type.or(proved) {
            let admitted = admits_equality_conversion(
                &source,
                node.value_type(),
                &units,
                exact.bounds(),
                exact.storage(),
            );
            if Self::completed(node, admitted)? {
                return Ok(());
            }
        }
        if matches!(node.value_type(), ValueType::Rational(_)) {
            return Err(Self::refuse(node, Obligation::RationalRange));
        }
        let required = match node.value_type() {
            ValueType::Int(target) => Interval::of_domain(target, exact),
            ValueType::Decimal(target) => decimal_hull(target, exact),
            _ => Ok(Interval::unbounded()),
        };
        let required = Self::completed(node, required)?;
        Err(Self::refuse(
            node,
            Obligation::Range {
                required: Box::new(Self::completed(node, required.proved(exact))?),
                proved: Box::new(Self::completed(node, interval.proved(exact))?),
                operand: OperandText::default(),
            },
        ))
    }
}

/// The point type of a numeric literal: an integer or a whole decimal is an
/// `Int` point, a rational its point domain, any other decimal the point
/// `Decimal` type at its normalized scale.
fn literal_type(value: Value, exact: Exact<'_>) -> Result<Option<ValueType>, Stop> {
    let point = |end: &Integer| exact.interval(exact.copy(end)?, exact.copy(end)?);
    Ok(match value {
        Value::Integer(value) => Some(ValueType::Int(point(&value)?)),
        Value::Rational(value) => Some(ValueType::Rational(RationalDomain::construct(
            point(value.numerator())?,
            point(value.denominator())?,
            exact.bounds(),
            exact.storage(),
        )?)),
        Value::Decimal(value) => {
            let value = value.normalized();
            if value.scale() == 0 {
                return Ok(Some(ValueType::Int(point(value.coefficient())?)));
            }
            DecimalType::from_bounds(
                exact.copy(value.coefficient())?,
                exact.copy(value.coefficient())?,
                u64::from(value.scale()),
                u64::from(value.scale()),
                RoundingMode::Exact,
                exact.bounds(),
                exact.storage(),
            )?
            .ok()
            .map(ValueType::Decimal)
        }
        _ => None,
    })
}

/// `value / 10^scale` rounded toward negative infinity.
fn floor_shifted(value: &Integer, scale: u32, exact: Exact<'_>) -> Result<Integer, Stop> {
    let power = Integer::power_of_ten(u64::from(scale), exact.bounds(), exact.storage())?;
    exact.quotient(DivisionProfile::Floor, value, &power)
}

/// `value / 10^scale` rounded toward positive infinity.
fn ceiling_shifted(value: &Integer, scale: u32, exact: Exact<'_>) -> Result<Integer, Stop> {
    exact.neg(&floor_shifted(&exact.neg(value)?, scale, exact)?)
}

/// The integer interval spanning every value a `Decimal` target admits: its
/// coefficient bounds read at the smallest and the largest membership scale,
/// rounded outward.
fn decimal_hull(target: &DecimalType, exact: Exact<'_>) -> Result<Interval, Stop> {
    let at = |scale: u32| -> Result<(Integer, Integer), Stop> {
        Ok((
            floor_shifted(target.lower(), scale, exact)?,
            ceiling_shifted(target.upper(), scale, exact)?,
        ))
    };
    let (low_a, high_a) = at(target.min_scale())?;
    let (low_b, high_b) = at(target.max_scale())?;
    Ok(Interval {
        lower: End::Finite(low_a.min(low_b)),
        upper: End::Finite(high_a.max(high_b)),
    })
}

/// An exact decimal value `numerator / 10^scale`, the endpoint of a
/// [`DecimalBounds`] interval.
struct Scaled {
    numerator: Integer,
    scale: u32,
}

impl Scaled {
    fn copy(&self, exact: Exact<'_>) -> Result<Self, Stop> {
        Ok(Self {
            numerator: exact.copy(&self.numerator)?,
            scale: self.scale,
        })
    }

    /// This value and `other` over their larger common scale.
    fn aligned(&self, other: &Self, exact: Exact<'_>) -> Result<(Integer, Integer, u32), Stop> {
        let scale = self.scale.max(other.scale);
        let lift = |value: &Self| {
            let power = Integer::power_of_ten(
                u64::from(scale - value.scale),
                exact.bounds(),
                exact.storage(),
            )?;
            exact.mul(&value.numerator, &power)
        };
        Ok((lift(self)?, lift(other)?, scale))
    }

    fn add(&self, other: &Self, exact: Exact<'_>) -> Result<Self, Stop> {
        let (a, b, scale) = self.aligned(other, exact)?;
        Ok(Self {
            numerator: exact.add(&a, &b)?,
            scale,
        })
    }

    fn sub(&self, other: &Self, exact: Exact<'_>) -> Result<Self, Stop> {
        let (a, b, scale) = self.aligned(other, exact)?;
        Ok(Self {
            numerator: exact.sub(&a, &b)?,
            scale,
        })
    }

    fn mul(&self, other: &Self, exact: Exact<'_>) -> Result<Self, Stop> {
        Ok(Self {
            numerator: exact.mul(&self.numerator, &other.numerator)?,
            scale: self.scale.saturating_add(other.scale),
        })
    }

    fn at_least(&self, other: &Self, exact: Exact<'_>) -> Result<bool, Stop> {
        let (a, b, _) = self.aligned(other, exact)?;
        Ok(a >= b)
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
    /// The bounds of `node`, or `None` when it has no exact interval.
    fn of(node: CheckedNode<'_>, exact: Exact<'_>) -> Result<Option<Self>, Stop> {
        let mut walk = BoundsWalk {
            exact,
            nodes: PhantomData,
        };
        match fold(&mut walk, node) {
            Ok(bounds) => Ok(Some(bounds)),
            Err(None) => Ok(None),
            Err(Some(stop)) => Err(stop),
        }
    }

    /// The point interval of a decimal literal's authored value.
    fn point(value: &filament_exact::Decimal, exact: Exact<'_>) -> Result<Self, Stop> {
        let point = Scaled {
            numerator: exact.copy(value.representation().coefficient())?,
            scale: value.representation().scale(),
        };
        Ok(Self {
            lower: point.copy(exact)?,
            upper: point,
        })
    }

    /// The interval of `operator` over `left` and `right`, or `None` for a
    /// quotient, which has no exact decimal interval.
    fn combine(
        operator: ArithmeticOperator,
        left: &Self,
        right: &Self,
        exact: Exact<'_>,
    ) -> Result<Option<Self>, Stop> {
        Ok(Some(match operator {
            ArithmeticOperator::Add => Self {
                lower: left.lower.add(&right.lower, exact)?,
                upper: left.upper.add(&right.upper, exact)?,
            },
            ArithmeticOperator::Subtract => Self {
                lower: left.lower.sub(&right.upper, exact)?,
                upper: left.upper.sub(&right.lower, exact)?,
            },
            ArithmeticOperator::Multiply => {
                let [first, second, third, fourth] = [
                    left.lower.mul(&right.lower, exact)?,
                    left.lower.mul(&right.upper, exact)?,
                    left.upper.mul(&right.lower, exact)?,
                    left.upper.mul(&right.upper, exact)?,
                ];
                let mut lower = first.copy(exact)?;
                let mut upper = first;
                for corner in [second, third, fourth] {
                    if lower.at_least(&corner, exact)? {
                        lower = corner.copy(exact)?;
                    }
                    if corner.at_least(&upper, exact)? {
                        upper = corner;
                    }
                }
                Self { lower, upper }
            }
            ArithmeticOperator::Divide => return Ok(None),
        }))
    }

    /// These bounds with the lower rounded down and the upper rounded up onto
    /// the grid of multiples of `10^-scale`.
    fn rounded_outward(self, scale: u32, exact: Exact<'_>) -> Result<Self, Stop> {
        let onto_grid = |value: Scaled, up: bool| -> Result<Scaled, Stop> {
            if value.scale <= scale {
                return Ok(value);
            }
            let shift = value.scale - scale;
            let numerator = if up {
                ceiling_shifted(&value.numerator, shift, exact)?
            } else {
                floor_shifted(&value.numerator, shift, exact)?
            };
            Ok(Scaled { numerator, scale })
        };
        Ok(Self {
            lower: onto_grid(self.lower, false)?,
            upper: onto_grid(self.upper, true)?,
        })
    }

    /// The values a declared `Decimal[..]` type admits: its coefficient
    /// bounds read at its smallest and its largest scale.
    fn declared(declared: &DecimalType, exact: Exact<'_>) -> Result<Self, Stop> {
        let at = |coefficient: &Integer, scale: u32| -> Result<Scaled, Stop> {
            Ok(Scaled {
                numerator: exact.copy(coefficient)?,
                scale,
            })
        };
        let (min, max) = (declared.min_scale(), declared.max_scale());
        let (lower_a, lower_b) = (at(declared.lower(), min)?, at(declared.lower(), max)?);
        let (upper_a, upper_b) = (at(declared.upper(), min)?, at(declared.upper(), max)?);
        Ok(Self {
            lower: if lower_a.at_least(&lower_b, exact)? {
                lower_b
            } else {
                lower_a
            },
            upper: if upper_a.at_least(&upper_b, exact)? {
                upper_a
            } else {
                upper_b
            },
        })
    }

    /// Whether every value of this interval is a member of `target` at the
    /// target's smallest and its largest scale.
    fn within(&self, target: &DecimalType, exact: Exact<'_>) -> Result<bool, Stop> {
        for scale in [target.min_scale(), target.max_scale()] {
            let lower = Scaled {
                numerator: exact.copy(target.lower())?,
                scale,
            };
            let upper = Scaled {
                numerator: exact.copy(target.upper())?,
                scale,
            };
            if !(self.lower.at_least(&lower, exact)? && upper.at_least(&self.upper, exact)?) {
                return Ok(false);
            }
        }
        Ok(true)
    }
}

/// [`DecimalBounds::of`] on the heap stack of [`fold`]: a `+ - *` node's
/// operands are entered left then right, and the first node with no exact
/// interval ends the walk (`Err(None)`), so the right operand of a failed
/// left is never read. A stop ends it as `Err(Some(stop))`.
struct BoundsWalk<'n, 'e> {
    exact: Exact<'e>,
    nodes: PhantomData<&'n ()>,
}

impl<'n> Fold for BoundsWalk<'n, '_> {
    type Node = CheckedNode<'n>;
    /// The decimal operation node, whose operator and type `exit` reads.
    type Frame = CheckedNode<'n>;
    type Out = DecimalBounds;
    type Err = Option<Stop>;

    fn enter(
        &mut self,
        node: CheckedNode<'n>,
        kids: &mut Kids<'_, '_, CheckedNode<'n>>,
    ) -> Result<Entered<CheckedNode<'n>, DecimalBounds>, Option<Stop>> {
        match node.kind() {
            NodeKind::Literal(CheckedLiteral(Value::Decimal(value))) => Ok(Entered::Done(
                DecimalBounds::point(value, self.exact).map_err(Some)?,
            )),
            NodeKind::Decimal { left, right, .. } => {
                kids.push(node.at(*left));
                kids.push(node.at(*right));
                Ok(Entered::Open(node))
            }
            _ => match node.value_type() {
                ValueType::Decimal(declared) => Ok(Entered::Done(
                    DecimalBounds::declared(declared, self.exact).map_err(Some)?,
                )),
                _ => Err(None),
            },
        }
    }

    fn exit(
        &mut self,
        node: CheckedNode<'n>,
        kids: &mut [DecimalBounds],
    ) -> Result<DecimalBounds, Option<Stop>> {
        let NodeKind::Decimal { operator, .. } = node.kind() else {
            return Err(None);
        };
        let [left, right] = kids else {
            return Err(None);
        };
        let bounds = DecimalBounds::combine(*operator, left, right, self.exact)
            .map_err(Some)?
            .ok_or(None)?;
        // A node whose own type rounds stores a grid value at its maximum
        // scale, which lies between the exact bounds rounded outward onto
        // that grid.
        match node.value_type() {
            ValueType::Decimal(own) if own.rounding() != RoundingMode::Exact => bounds
                .rounded_outward(own.max_scale(), self.exact)
                .map_err(Some),
            _ => Ok(bounds),
        }
    }
}

#[cfg(test)]
mod stack_safe_tests {
    use super::*;
    use crate::check::source_facts::{BodyBuilder, NodeDraft, SourceFactsCell};
    use crate::check::stage_exec::StageExec;
    use crate::small_stack::on_small_stack;
    use filament_checked::node::NodeId;
    use filament_checked::CheckedBody;
    use filament_exact::Decimal;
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

    fn decimal_type(
        lower: i64,
        upper: i64,
        rounding: RoundingMode,
        exact: Exact<'_>,
    ) -> DecimalType {
        DecimalType::from_bounds(
            Integer::from(lower),
            Integer::from(upper),
            0,
            2,
            rounding,
            exact.bounds(),
            exact.storage(),
        )
        .expect("within the fixture limits")
        .expect("a well-formed decimal type")
    }

    fn decimal(coefficient: i64, scale: u32, exact: Exact<'_>) -> Decimal {
        Decimal::from_coefficient(
            Integer::from(coefficient),
            scale,
            exact.bounds(),
            exact.storage(),
        )
        .expect("within the fixture limits")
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

    fn build(tree: &Tree, body: &mut BodyBuilder, exact: Exact<'_>) -> NodeDraft {
        match tree {
            Tree::Literal(coefficient, scale) => node(
                NodeKind::Literal(CheckedLiteral(Value::Decimal(decimal(
                    *coefficient,
                    *scale,
                    exact,
                )))),
                ValueType::Decimal(decimal_type(-9, 9, RoundingMode::Exact, exact)),
            ),
            Tree::Declared => node(
                NodeKind::Literal(CheckedLiteral(Value::Integer(Integer::from(0_i64)))),
                ValueType::Decimal(decimal_type(-5, 7, RoundingMode::Exact, exact)),
            ),
            Tree::NoInterval => node(
                NodeKind::Literal(CheckedLiteral(Value::Integer(Integer::from(0_i64)))),
                ValueType::Integer,
            ),
            Tree::Operation(operator, rounding, left, right) => {
                let left = build(left, body, exact);
                let left = body.push(left);
                let right = build(right, body, exact);
                let right = body.push(right);
                node(
                    NodeKind::Decimal {
                        operator: *operator,
                        left,
                        right,
                        target: decimal_type(-9, 9, *rounding, exact),
                    },
                    ValueType::Decimal(decimal_type(-9, 9, *rounding, exact)),
                )
            }
        }
    }

    fn body_of(tree: &Tree, exact: Exact<'_>) -> CheckedBody {
        let mut body = BodyBuilder::default();
        let root = build(tree, &mut body, exact);
        body.finish(root, &SourceFactsCell::default())
    }

    /// The old recursive body of [`DecimalBounds::of`].
    fn of_recursive(node: CheckedNode<'_>, exact: Exact<'_>) -> Option<DecimalBounds> {
        match node.kind() {
            NodeKind::Literal(CheckedLiteral(Value::Decimal(value))) => {
                Some(DecimalBounds::point(value, exact).expect("within the fixture limits"))
            }
            NodeKind::Decimal {
                operator,
                left,
                right,
                ..
            } => {
                let (left, right) = (
                    of_recursive(node.at(*left), exact)?,
                    of_recursive(node.at(*right), exact)?,
                );
                let bounds = DecimalBounds::combine(*operator, &left, &right, exact)
                    .expect("within the fixture limits")?;
                // A node whose own type rounds stores a grid value at its maximum
                // scale, which lies between the exact bounds rounded outward onto
                // that grid.
                Some(match node.value_type() {
                    ValueType::Decimal(own) if own.rounding() != RoundingMode::Exact => bounds
                        .rounded_outward(own.max_scale(), exact)
                        .expect("within the fixture limits"),
                    _ => bounds,
                })
            }
            _ => match node.value_type() {
                ValueType::Decimal(declared) => Some(
                    DecimalBounds::declared(declared, exact).expect("within the fixture limits"),
                ),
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
        let exec = StageExec::roomy();
        let exact = Exact::new(exec.bounds(), exec.storage());
        let (mut some, mut none) = (0_usize, 0_usize);
        for tree in trees(2) {
            let body = body_of(&tree, exact);
            let walked =
                parts(DecimalBounds::of(body.root(), exact).expect("within the fixture limits"));
            let recursed = parts(of_recursive(body.root(), exact));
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
            let exec = StageExec::roomy();
            let exact = Exact::new(exec.bounds(), exec.storage());
            let literal = || {
                node(
                    NodeKind::Literal(CheckedLiteral(Value::Decimal(decimal(1, 0, exact)))),
                    ValueType::Decimal(decimal_type(-9, 9, RoundingMode::Exact, exact)),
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
                        target: decimal_type(-9, 9, RoundingMode::Exact, exact),
                    },
                    ValueType::Decimal(decimal_type(-9, 9, RoundingMode::Exact, exact)),
                ));
            }
            let body = body.finish_pushed(&SourceFactsCell::default());
            let bounds = DecimalBounds::of(body.root(), exact)
                .expect("within the fixture limits")
                .expect("a sum of literals is bounded");
            assert_eq!(bounds.lower.numerator, Integer::from(DEPTH + 1));
            assert_eq!(bounds.upper.numerator, Integer::from(DEPTH + 1));
        });
    }
}
