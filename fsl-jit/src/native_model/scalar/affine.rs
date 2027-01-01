// SPDX-License-Identifier: AGPL-3.0-or-later
//! Bind a residual affine equality to a complete, simultaneous packed write.

use super::{
    allocation, arithmetic_expr, disjoint_arithmetic_arms, field_operand, interval,
    packed_arithmetic_field, ArithmeticComparison as Comparison, BoundArguments, Domain, Expr,
    ModelKeyExpansionError, NativeClause, NativeFieldLayout, PackedArithmeticField as Field,
    PreparedArithmeticArm as Arm, PreparedArithmeticExpr as Arithmetic,
    PreparedArithmeticGuard as Guard, PreparedArithmeticWrite as Write, MAX_ARITHMETIC_DEPTH,
    MAX_ARITHMETIC_TERMS,
};
use ix_trace_rs::implements;

const WORD_BITS: usize = u64::BITS as usize;
type Fields = [Option<Field>; WORD_BITS];
type Range = (i128, i128);

struct Linear {
    constant: i128,
    parent: [i8; WORD_BITS],
    unknown: i8,
}

impl Linear {
    fn constant(constant: i128) -> Self {
        Self {
            constant,
            parent: [0; WORD_BITS],
            unknown: 0,
        }
    }

    fn parent(field: Field, fields: &mut Fields) -> Option<Self> {
        let slot = fields.get_mut(field.shift)?;
        if slot.is_some_and(|prior| prior != field) {
            return None;
        }
        *slot = Some(field);
        let mut linear = Self::constant(0);
        linear.parent[field.shift] = 1;
        Some(linear)
    }

    fn combine(mut self, rhs: Self, subtract: bool) -> Option<Self> {
        if subtract {
            self.constant = self.constant.checked_sub(rhs.constant)?;
            self.unknown = self.unknown.checked_sub(rhs.unknown)?;
            for (left, right) in self.parent.iter_mut().zip(rhs.parent) {
                *left = left.checked_sub(right)?;
            }
        } else {
            self.constant = self.constant.checked_add(rhs.constant)?;
            self.unknown = self.unknown.checked_add(rhs.unknown)?;
            for (left, right) in self.parent.iter_mut().zip(rhs.parent) {
                *left = left.checked_add(right)?;
            }
        }
        Some(self)
    }

    fn expression(&self, fields: &Fields) -> Option<Arithmetic> {
        if self.unknown != 0 {
            return None;
        }
        let mut expression = None;
        for (&coefficient, field) in self.parent.iter().zip(fields) {
            let combine = match coefficient {
                0 => continue,
                1 => Arithmetic::Add,
                -1 => Arithmetic::Subtract,
                _ => return None,
            };
            let field = Arithmetic::ParentField((*field)?);
            expression = Some(match expression {
                None if coefficient == 1 => field,
                other => combine(
                    Box::new(other.unwrap_or(Arithmetic::Constant(0))),
                    Box::new(field),
                ),
            });
        }
        Some(match expression {
            None => Arithmetic::Constant(self.constant),
            Some(expression) if self.constant == 0 => expression,
            Some(expression) => Arithmetic::Add(
                Box::new(expression),
                Box::new(Arithmetic::Constant(self.constant)),
            ),
        })
    }

    fn at_boundary(&self, basis: &Self, boundary: i128) -> Option<i128> {
        if self.parent.iter().all(|&coefficient| coefficient == 0) {
            return Some(self.constant);
        }
        let basis_value = boundary.checked_sub(basis.constant)?;
        if self.parent == basis.parent {
            self.constant.checked_add(basis_value)
        } else if self
            .parent
            .iter()
            .zip(basis.parent)
            .all(|(&left, right)| right.checked_neg() == Some(left))
        {
            self.constant.checked_sub(basis_value)
        } else {
            None
        }
    }
}

fn prepared(expression: &Arithmetic, fields: &mut Fields) -> Option<Linear> {
    match expression {
        Arithmetic::Constant(value) => Some(Linear::constant(*value)),
        Arithmetic::ParentField(field) => Linear::parent(*field, fields),
        Arithmetic::Add(left, right) | Arithmetic::Subtract(left, right) => prepared(left, fields)?
            .combine(
                prepared(right, fields)?,
                matches!(expression, Arithmetic::Subtract(..)),
            ),
    }
}

struct Equation<'a> {
    clause: &'a NativeClause,
    layout: &'a [NativeFieldLayout],
    arguments: BoundArguments<'a>,
    fixed: &'a [Write],
    missing: Field,
    fields: Fields,
    remaining: usize,
}

impl Equation<'_> {
    fn expression(&mut self, index: usize, pre: bool, depth: usize) -> Option<(Linear, Range)> {
        if depth == MAX_ARITHMETIC_DEPTH {
            return None;
        }
        self.remaining = self.remaining.checked_sub(1)?;
        let node = self.clause.nodes.get(index)?;
        let Domain::Integer { .. } = node.domain else {
            return None;
        };
        let domain = interval(&node.domain)?;
        let mut child =
            |child, pre| (child < index).then(|| self.expression(child, pre, depth + 1))?;
        let (linear, range) = match node.expression {
            Expr::Field { .. } => {
                let (pre, field) = field_operand(self.clause, (index, pre), self.layout)?;
                let field = packed_arithmetic_field(field)?;
                let linear = if pre {
                    Linear::parent(field, &mut self.fields)?
                } else if field == self.missing {
                    let mut linear = Linear::constant(0);
                    linear.unknown = 1;
                    linear
                } else {
                    let write = self.fixed.iter().find(|write| write.target == field)?;
                    prepared(&write.value, &mut self.fields)?
                };
                (linear, (field.lower, field.upper))
            }
            Expr::Literal(_) | Expr::Local(_) => {
                let arithmetic = arithmetic_expr(
                    self.clause,
                    index,
                    self.layout,
                    self.arguments,
                    pre,
                    0,
                    &mut 1,
                )?;
                (
                    prepared(&arithmetic, &mut self.fields)?,
                    arithmetic.bounds(&[])?,
                )
            }
            Expr::Pre(index) => child(index, true)?,
            Expr::IntegerIdentity(index) | Expr::Coerce { value: index, .. } => child(index, pre)?,
            Expr::IntegerAdd(left, right) | Expr::IntegerSubtract(left, right, _) => {
                let (left, (a, b)) = child(left, pre)?;
                let (right, (c, d)) = child(right, pre)?;
                let subtract = matches!(node.expression, Expr::IntegerSubtract(..));
                let range = if subtract {
                    (a.checked_sub(d)?, b.checked_sub(c)?)
                } else {
                    (a.checked_add(c)?, b.checked_add(d)?)
                };
                (left.combine(right, subtract)?, range)
            }
            _ => return None,
        };
        // Algebraic cancellation must not erase any checked partial numeric
        // intermediate from the original clause.
        (domain.0 <= range.0 && range.1 <= domain.1).then_some((linear, range))
    }
}

fn bind_equation(
    clause: &NativeClause,
    (left, right): (usize, usize),
    layout: &[NativeFieldLayout],
    arguments: BoundArguments<'_>,
    frame: u64,
    arm: &Arm,
) -> Option<(Write, Guard, Guard)> {
    let written = arm.writes.iter().try_fold(0, |written, write| {
        (written & write.target.mask == 0 && write.target.mask & !frame == 0)
            .then_some(written | write.target.mask)
    })?;
    let missing = frame & !written;
    let target = layout
        .iter()
        .filter_map(packed_arithmetic_field)
        .find(|field| field.mask == missing)?;
    let mut equation = Equation {
        clause,
        layout,
        arguments,
        fixed: &arm.writes,
        missing: target,
        fields: [None; WORD_BITS],
        remaining: MAX_ARITHMETIC_TERMS,
    };
    let (left, _) = equation.expression(left, false, 0)?;
    let (right, _) = equation.expression(right, false, 0)?;
    let mut result = left.combine(right, true)?;
    match result.unknown {
        1 => result = Linear::constant(0).combine(result, true)?,
        -1 => {}
        _ => return None,
    }
    result.unknown = 0;
    let value = result.expression(&equation.fields)?;
    value.bounds(&[])?;

    let constant = result.constant;
    result.constant = 0;
    let negative = result.parent.iter().find(|&&coefficient| coefficient != 0) == Some(&-1);
    let (lower, upper) = if negative {
        result = Linear::constant(0).combine(result, true)?;
        (
            constant.checked_sub(target.upper)?,
            constant.checked_sub(target.lower)?,
        )
    } else {
        (
            target.lower.checked_sub(constant)?,
            target.upper.checked_sub(constant)?,
        )
    };
    let guard = |comparison, bound| {
        let expression = result.expression(&equation.fields)?;
        expression.bounds(&[])?;
        Some(Guard {
            left: expression,
            comparison,
            right: Arithmetic::Constant(bound),
        })
    };
    Some((
        Write { target, value },
        guard(Comparison::GreaterEqual, lower)?,
        guard(Comparison::LessEqual, upper)?,
    ))
}

/// Fill the single unwritten integer field from one unit-coefficient equality.
#[implements("FR-1070-AC-1", "FR-1097-AC-9")]
pub(super) fn complete_arm(
    clause: &NativeClause,
    pending: &[(usize, usize)],
    fields: &[NativeFieldLayout],
    args: BoundArguments<'_>,
    frame: u64,
    arm: &mut Arm,
) -> Result<bool, ModelKeyExpansionError> {
    let [equality] = pending else {
        return Ok(false);
    };
    let Some((write, lower, upper)) = bind_equation(clause, *equality, fields, args, frame, arm)
    else {
        return Ok(false);
    };
    arm.guards
        .try_reserve(2)
        .map_err(|_| allocation(2 * std::mem::size_of::<Guard>()))?;
    arm.writes
        .try_reserve(1)
        .map_err(|_| allocation(std::mem::size_of::<Write>()))?;
    arm.guards.extend([lower, upper]);
    arm.writes.push(write);
    Ok(arm.writes.iter().all(|write| {
        write
            .value
            .bounds(&arm.guards)
            .is_some_and(|(lower, upper)| {
                write.target.lower <= lower && upper <= write.target.upper
            })
    }))
}

fn difference(left: &Arithmetic, right: &Arithmetic, fields: &mut Fields) -> Option<Linear> {
    prepared(left, fields)?.combine(prepared(right, fields)?, true)
}

fn boundary_exclusion(previous: &Arm, current: &Arm) -> Option<Guard> {
    for guard in &previous.guards {
        let Some((expression, _, _)) = guard.restriction() else {
            continue;
        };
        let (a, b) = expression.bounds(&previous.guards)?;
        let (c, d) = expression.bounds(&current.guards)?;
        let boundary = a.max(c);
        if boundary != b.min(d) {
            continue;
        }
        let mut fields = [None; WORD_BITS];
        let basis = prepared(expression, &mut fields)?;
        // Removing this boundary from the later arm is valid only if the
        // previous arm covers every remaining point at that boundary.
        let covered = previous.guards.iter().all(|guard| {
            current.guards.iter().any(|known| {
                known.left == guard.left
                    && known.right == guard.right
                    && (known.comparison.ordering_mask() & !guard.comparison.ordering_mask()) == 0
            }) || difference(&guard.left, &guard.right, &mut fields)
                .and_then(|value| value.at_boundary(&basis, boundary))
                .is_some_and(|value| {
                    let mask = if value < 0 {
                        1
                    } else if value == 0 {
                        2
                    } else {
                        4
                    };
                    guard.comparison.ordering_mask() & mask != 0
                })
        });
        if !covered {
            continue;
        }
        let same_writes = previous.writes.len() == current.writes.len()
            && previous.writes.iter().all(|write| {
                current
                    .writes
                    .iter()
                    .find(|other| other.target == write.target)
                    .is_some_and(|other| {
                        difference(&write.value, &other.value, &mut fields)
                            .and_then(|value| value.at_boundary(&basis, boundary))
                            == Some(0)
                    })
            });
        if same_writes {
            return Some(Guard {
                left: basis.expression(&fields)?,
                comparison: Comparison::NotEqual,
                right: Arithmetic::Constant(boundary),
            });
        }
    }
    None
}

/// Assign a shared deterministic boundary to its first arm without introducing
/// a second candidate or removing a state unique to a later arm.
#[implements("FR-1070-AC-1", "FR-1097-AC-9")]
pub(super) fn coalesce_arm(arms: &[Arm], arm: &mut Arm) -> Result<bool, ModelKeyExpansionError> {
    for previous in arms {
        if disjoint_arithmetic_arms(previous, arm) {
            continue;
        }
        let Some(exclusion) = boundary_exclusion(previous, arm) else {
            return Ok(false);
        };
        arm.guards
            .try_reserve(1)
            .map_err(|_| allocation(std::mem::size_of::<Guard>()))?;
        arm.guards.push(exclusion);
    }
    Ok(true)
}

#[cfg(test)]
mod tests {
    use super::*;
    use ix_trace_rs::trace;

    const NARROW: Field = Field {
        mask: 3,
        shift: 0,
        lower: 0,
        upper: 3,
    };
    const WIDE: Field = Field {
        mask: 28,
        shift: 2,
        lower: 0,
        upper: 5,
    };

    fn sum() -> Arithmetic {
        Arithmetic::Add(
            Box::new(Arithmetic::ParentField(NARROW)),
            Box::new(Arithmetic::ParentField(WIDE)),
        )
    }

    fn arms(second_wide: i128) -> (Arm, Arm) {
        let limit = |comparison| Guard {
            left: sum(),
            comparison,
            right: Arithmetic::Constant(5),
        };
        (
            Arm {
                guards: vec![limit(Comparison::LessEqual)],
                writes: vec![
                    Write {
                        target: NARROW,
                        value: Arithmetic::Constant(0),
                    },
                    Write {
                        target: WIDE,
                        value: sum(),
                    },
                ],
            },
            Arm {
                guards: vec![limit(Comparison::GreaterEqual)],
                writes: vec![
                    Write {
                        target: NARROW,
                        value: Arithmetic::Subtract(
                            Box::new(sum()),
                            Box::new(Arithmetic::Constant(5)),
                        ),
                    },
                    Write {
                        target: WIDE,
                        value: Arithmetic::Constant(second_wide),
                    },
                ],
            },
        )
    }

    #[test]
    #[trace("FR-1070-AC-1", "FR-1097-AC-9")]
    fn affine_boundary_coalesces_only_equal_and_covered_writes() {
        let (first, mut second) = arms(5);
        assert!(coalesce_arm(&[first], &mut second).unwrap());
        let exclusion = second.guards.last().unwrap();
        assert!(matches!(exclusion.comparison, Comparison::NotEqual));
        assert!(exclusion.left == sum());
        assert!(exclusion.right == Arithmetic::Constant(5));

        let (first, mut second) = arms(4);
        assert!(!coalesce_arm(&[first], &mut second).unwrap());

        let (mut first, mut second) = arms(5);
        first.guards.push(Guard {
            left: Arithmetic::ParentField(NARROW),
            comparison: Comparison::Equal,
            right: Arithmetic::Constant(1),
        });
        assert!(!coalesce_arm(&[first], &mut second).unwrap());
    }
}
