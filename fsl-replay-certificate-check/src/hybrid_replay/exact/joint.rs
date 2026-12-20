// SPDX-License-Identifier: AGPL-3.0-or-later
//! Exact existential reset constraints. Symbolic execution preserves division
//! holes and left-to-right Boolean evaluation in a finite sign decision DAG.
//! Every branch's polynomials are collected before CAD projection or witness
//! search, so an early witness cannot hide a later time-cell boundary.

use std::cmp::Ordering;
use std::rc::Rc;

use fsl_semantics::check::{ArithmeticOp, CompareOp, LogicOp};
use ix_trace_rs::implements;

use super::super::eval::{Constant, Env};
use super::super::expand::Exp;
use super::super::poly::{one, Poly};
use super::super::real::ExactReal;
use super::super::trace::zero;
use super::super::{ExactGap, HybridCheck, HybridReplayRefusal};
use super::cad::{self, Kernel, Polynomial};

type Result<T> = std::result::Result<T, HybridReplayRefusal>;
type Node = Rc<Decision>;

pub(super) struct Joint {
    pub(super) variables: Vec<usize>,
    pub(super) conjuncts: Vec<Exp>,
}

struct Fraction {
    numerator: Polynomial,
    denominator: Polynomial,
}

impl Fraction {
    fn of(numerator: Polynomial) -> Self {
        Self {
            numerator,
            denominator: Polynomial::constant(one()),
        }
    }

    fn arithmetic(&self, op: ArithmeticOp, b: &Self, meter: &HybridCheck<'_>) -> Result<Self> {
        let (numerator, denominator) = match op {
            ArithmeticOp::Add | ArithmeticOp::Sub => {
                let a = self.numerator.mul(&b.denominator, meter)?;
                let b_top = b.numerator.mul(&self.denominator, meter)?;
                let numerator = match op {
                    ArithmeticOp::Add => a.add(&b_top, meter)?,
                    ArithmeticOp::Sub => a.sub(&b_top, meter)?,
                    ArithmeticOp::Mul | ArithmeticOp::Div => unreachable!("an additive operation"),
                };
                (numerator, self.denominator.mul(&b.denominator, meter)?)
            }
            ArithmeticOp::Mul => (
                self.numerator.mul(&b.numerator, meter)?,
                self.denominator.mul(&b.denominator, meter)?,
            ),
            ArithmeticOp::Div => (
                self.numerator.mul(&b.denominator, meter)?,
                self.denominator.mul(&b.numerator, meter)?,
            ),
        };
        Ok(Self {
            numerator,
            denominator,
        })
    }
}

/// Undefined leaves represent hypothetical assignments with no value. They
/// never satisfy the existential; actual trace evaluation retains its own
/// existing cause and locus through the ordinary replay evaluator.
enum Decision {
    Number(Fraction),
    Boolean(bool),
    Undefined,
    Sign {
        polynomial: Polynomial,
        less: Node,
        equal: Node,
        greater: Node,
    },
}

impl Drop for Decision {
    fn drop(&mut self) {
        filament_walk::drop_children(self, Self::take_children);
    }
}

impl Decision {
    /// Move the branches this node alone owns onto `out`; a branch another
    /// node shares is left to its last owner (the iterative drop of
    /// FR-356-AC-8).
    fn take_children(&mut self, out: &mut Vec<Self>) {
        if let Self::Sign {
            less,
            equal,
            greater,
            ..
        } = self
        {
            let placeholder = Rc::new(Self::Undefined);
            for child in [less, equal, greater] {
                if Rc::strong_count(child) == 1 {
                    let owned = std::mem::replace(child, placeholder.clone());
                    if let Ok(decision) = Rc::try_unwrap(owned) {
                        out.push(decision);
                    }
                }
            }
        }
    }
}

impl Decision {
    fn boolean(value: bool) -> Node {
        Rc::new(Self::Boolean(value))
    }

    #[implements("FR-356-AC-5")]
    fn select(condition: &Node, yes: &Node, no: &Node, meter: &HybridCheck<'_>) -> Result<Node> {
        enum Task<'n> {
            Enter(&'n Node),
            Leave(&'n Polynomial),
        }
        let mut work = vec![Task::Enter(condition)];
        let mut done: Vec<Node> = Vec::new();
        while let Some(task) = work.pop() {
            match task {
                Task::Enter(node) => {
                    meter.visit()?;
                    match node.as_ref() {
                        Self::Boolean(true) => done.push(yes.clone()),
                        Self::Boolean(false) => done.push(no.clone()),
                        Self::Undefined => done.push(node.clone()),
                        Self::Number(_) => return Err(ExactGap::IllKindedTerm.into()),
                        Self::Sign {
                            polynomial,
                            less,
                            equal,
                            greater,
                        } => {
                            work.push(Task::Leave(polynomial));
                            work.push(Task::Enter(greater));
                            work.push(Task::Enter(equal));
                            work.push(Task::Enter(less));
                        }
                    }
                }
                Task::Leave(polynomial) => {
                    let greater = done.pop().expect("a greater branch");
                    let equal = done.pop().expect("an equal branch");
                    let less = done.pop().expect("a less branch");
                    done.push(Rc::new(Self::Sign {
                        polynomial: polynomial.copy(meter)?,
                        less,
                        equal,
                        greater,
                    }));
                }
            }
        }
        Ok(done.pop().expect("the root's decision"))
    }

    #[implements("FR-356-AC-5")]
    fn binary(a: &Node, b: &Node, op: Operation, meter: &HybridCheck<'_>) -> Result<Node> {
        enum Task<'n> {
            Enter(&'n Node, &'n Node),
            Leave(&'n Polynomial),
        }
        let mut work = vec![Task::Enter(a, b)];
        let mut done: Vec<Node> = Vec::new();
        while let Some(task) = work.pop() {
            match task {
                Task::Enter(a, b) => {
                    meter.visit()?;
                    // Split over the left operand's branches first, then the
                    // right's, each against the other held fixed.
                    let split = match (a.as_ref(), b.as_ref()) {
                        (Self::Undefined, _) => {
                            done.push(a.clone());
                            continue;
                        }
                        (
                            Self::Sign {
                                polynomial,
                                less,
                                equal,
                                greater,
                            },
                            _,
                        ) => Some((polynomial, [less, equal, greater], true)),
                        (_, Self::Undefined) => {
                            done.push(b.clone());
                            continue;
                        }
                        (
                            _,
                            Self::Sign {
                                polynomial,
                                less,
                                equal,
                                greater,
                            },
                        ) => Some((polynomial, [less, equal, greater], false)),
                        _ => None,
                    };
                    if let Some((polynomial, children, left)) = split {
                        work.push(Task::Leave(polynomial));
                        for child in children.into_iter().rev() {
                            work.push(if left {
                                Task::Enter(child, b)
                            } else {
                                Task::Enter(a, child)
                            });
                        }
                    } else {
                        done.push(Self::binary_leaf(a, b, op, meter)?);
                    }
                }
                Task::Leave(polynomial) => {
                    let greater = done.pop().expect("a greater branch");
                    let equal = done.pop().expect("an equal branch");
                    let less = done.pop().expect("a less branch");
                    done.push(Rc::new(Self::Sign {
                        polynomial: polynomial.copy(meter)?,
                        less,
                        equal,
                        greater,
                    }));
                }
            }
        }
        Ok(done.pop().expect("the root's decision"))
    }

    /// `op` over two values that split on no polynomial.
    fn binary_leaf(a: &Node, b: &Node, op: Operation, meter: &HybridCheck<'_>) -> Result<Node> {
        let (Self::Number(a), Self::Number(b)) = (a.as_ref(), b.as_ref()) else {
            return Err(ExactGap::IllKindedTerm.into());
        };
        Ok(match op {
            Operation::Arithmetic(operation) => {
                let value = Rc::new(Self::Number(a.arithmetic(operation, b, meter)?));
                if operation == ArithmeticOp::Div {
                    Rc::new(Self::Sign {
                        polynomial: b.numerator.copy(meter)?,
                        less: value.clone(),
                        equal: Rc::new(Self::Undefined),
                        greater: value,
                    })
                } else {
                    value
                }
            }
            Operation::Compare(operation) => {
                let difference = a.arithmetic(ArithmeticOp::Sub, b, meter)?;
                let holds = |sign| {
                    Self::boolean(match operation {
                        CompareOp::Eq => sign == Ordering::Equal,
                        CompareOp::Ne => sign != Ordering::Equal,
                        CompareOp::Lt => sign == Ordering::Less,
                        CompareOp::Le => sign != Ordering::Greater,
                        CompareOp::Gt => sign == Ordering::Greater,
                        CompareOp::Ge => sign != Ordering::Less,
                    })
                };
                let positive = Rc::new(Self::Sign {
                    polynomial: difference.numerator.copy(meter)?,
                    less: holds(Ordering::Less),
                    equal: holds(Ordering::Equal),
                    greater: holds(Ordering::Greater),
                });
                if difference.denominator.constant_sign() == Some(Ordering::Greater) {
                    return Ok(positive);
                }
                let negative = Rc::new(Self::Sign {
                    polynomial: difference.numerator,
                    less: holds(Ordering::Greater),
                    equal: holds(Ordering::Equal),
                    greater: holds(Ordering::Less),
                });
                Rc::new(Self::Sign {
                    polynomial: difference.denominator,
                    less: negative,
                    equal: Rc::new(Self::Undefined),
                    greater: positive,
                })
            }
        })
    }

    #[implements("FR-356-AC-5")]
    fn collect(
        node: &Node,
        set: &mut Vec<Polynomial>,
        visited: &mut std::collections::BTreeSet<usize>,
        meter: &HybridCheck<'_>,
    ) -> Result<()> {
        let mut pending = vec![node];
        while let Some(node) = pending.pop() {
            meter.visit()?;
            // Rc identity avoids traversing shared continuations repeatedly.
            if !visited.insert(Rc::as_ptr(node) as usize) {
                continue;
            }
            match node.as_ref() {
                Self::Sign {
                    polynomial,
                    less,
                    equal,
                    greater,
                } => {
                    if !set.contains(polynomial) {
                        set.push(polynomial.copy(meter)?);
                    }
                    pending.extend([greater, equal, less]);
                }
                Self::Number(_) | Self::Boolean(_) | Self::Undefined => {}
            }
        }
        Ok(())
    }

    #[implements("FR-356-AC-5")]
    fn holds(node: &Node, kernel: &mut Kernel<'_>) -> Result<bool> {
        let mut node = node;
        loop {
            kernel.meter.visit()?;
            match node.as_ref() {
                Self::Boolean(value) => return Ok(*value),
                Self::Undefined => return Ok(false),
                Self::Number(_) => return Err(ExactGap::IllKindedTerm.into()),
                Self::Sign {
                    polynomial,
                    less,
                    equal,
                    greater,
                } => {
                    node = match kernel.sign(polynomial)? {
                        Ordering::Less => less,
                        Ordering::Equal => equal,
                        Ordering::Greater => greater,
                    };
                }
            }
        }
    }
}

#[derive(Clone, Copy)]
enum Operation {
    Arithmetic(ArithmeticOp),
    Compare(CompareOp),
}

impl Joint {
    #[implements("FR-356-AC-5")]
    fn lower(&self, exp: &Exp, env: &Env<'_>, meter: &HybridCheck<'_>) -> Result<Node> {
        enum Task<'e> {
            Enter(&'e Exp),
            Leave(&'e Exp),
        }
        let number = |p| Rc::new(Decision::Number(Fraction::of(p)));
        let mut work = vec![Task::Enter(exp)];
        let mut done: Vec<Node> = Vec::new();
        while let Some(task) = work.pop() {
            match task {
                Task::Enter(exp) => {
                    meter.visit()?;
                    match exp {
                        Exp::Number(q) => done.push(number(Polynomial::constant(meter.copy(q)?))),
                        Exp::Boolean(b) => done.push(Decision::boolean(*b)),
                        Exp::Variable(i) => {
                            done.push(
                                if let Some(coordinate) = self.variables.iter().position(|v| v == i)
                                {
                                    number(Polynomial::variable(coordinate + 1))
                                } else {
                                    number(Polynomial::time(
                                        env.variables.get(*i).ok_or(ExactGap::IllKindedTerm)?,
                                        meter,
                                    )?)
                                },
                            );
                        }
                        Exp::Activation(i) => done.push(number(Polynomial::time(
                            env.activation.get(*i).ok_or(ExactGap::IllKindedTerm)?,
                            meter,
                        )?)),
                        Exp::Capture(i) => {
                            done.push(
                                match env.captures.get(*i).ok_or(ExactGap::IllKindedTerm)? {
                                    Constant::Number(q) => {
                                        number(Polynomial::constant(meter.copy(q)?))
                                    }
                                    Constant::Boolean(b) => Decision::boolean(*b),
                                },
                            );
                        }
                        Exp::Parameter(_) | Exp::Recursive(_) => {
                            return Err(ExactGap::RecursiveCall.into())
                        }
                        Exp::Negate(a) | Exp::Not(a) | Exp::Ranged { value: a, .. } => {
                            work.push(Task::Leave(exp));
                            work.push(Task::Enter(a));
                        }
                        Exp::Arithmetic(_, a, b, _)
                        | Exp::Compare(_, a, b)
                        | Exp::Logic(_, a, b) => {
                            work.push(Task::Leave(exp));
                            work.push(Task::Enter(b));
                            work.push(Task::Enter(a));
                        }
                        Exp::Conditional(c, a, b, _) => {
                            work.push(Task::Leave(exp));
                            work.push(Task::Enter(b));
                            work.push(Task::Enter(a));
                            work.push(Task::Enter(c));
                        }
                    }
                }
                Task::Leave(exp) => {
                    let lowered = match exp {
                        Exp::Negate(_) => {
                            let a = done.pop().expect("an operand");
                            Decision::binary(
                                &number(Polynomial::constant(zero())),
                                &a,
                                Operation::Arithmetic(ArithmeticOp::Sub),
                                meter,
                            )?
                        }
                        Exp::Not(_) => {
                            let a = done.pop().expect("an operand");
                            Decision::select(
                                &a,
                                &Decision::boolean(false),
                                &Decision::boolean(true),
                                meter,
                            )?
                        }
                        Exp::Arithmetic(op, ..) => {
                            let b = done.pop().expect("a right operand");
                            let a = done.pop().expect("a left operand");
                            Decision::binary(&a, &b, Operation::Arithmetic(*op), meter)?
                        }
                        Exp::Compare(op, ..) => {
                            let b = done.pop().expect("a right operand");
                            let a = done.pop().expect("a left operand");
                            Decision::binary(&a, &b, Operation::Compare(*op), meter)?
                        }
                        Exp::Logic(op, ..) => {
                            let b = done.pop().expect("a right operand");
                            let a = done.pop().expect("a left operand");
                            match op {
                                LogicOp::And => {
                                    Decision::select(&a, &b, &Decision::boolean(false), meter)?
                                }
                                LogicOp::Or => {
                                    Decision::select(&a, &Decision::boolean(true), &b, meter)?
                                }
                                LogicOp::Implies => {
                                    Decision::select(&a, &b, &Decision::boolean(true), meter)?
                                }
                            }
                        }
                        Exp::Conditional(..) => {
                            let b = done.pop().expect("an else operand");
                            let a = done.pop().expect("a then operand");
                            let c = done.pop().expect("a condition");
                            Decision::select(&c, &a, &b, meter)?
                        }
                        Exp::Ranged { range, .. } => {
                            let value = done.pop().expect("an operand");
                            let mut inside = Decision::boolean(true);
                            for (bound, op) in
                                [(&range.lower, CompareOp::Ge), (&range.upper, CompareOp::Le)]
                            {
                                if let Some(bound) = bound {
                                    let check = Decision::binary(
                                        &value,
                                        &number(Polynomial::constant(meter.copy(bound)?)),
                                        Operation::Compare(op),
                                        meter,
                                    )?;
                                    inside = Decision::select(
                                        &inside,
                                        &check,
                                        &Decision::boolean(false),
                                        meter,
                                    )?;
                                }
                            }
                            Decision::select(&inside, &value, &Rc::new(Decision::Undefined), meter)?
                        }
                        _ => unreachable!("a leaf is never left"),
                    };
                    done.push(lowered);
                }
            }
        }
        Ok(done.pop().expect("the root's decision"))
    }

    pub(super) fn has_witness(
        &self,
        env: &Env<'_>,
        at: &ExactReal,
        decisions: &mut Vec<Poly>,
        meter: &HybridCheck<'_>,
    ) -> Result<bool> {
        let mut body = Decision::boolean(true);
        for conjunct in &self.conjuncts {
            let part = self.lower(conjunct, env, meter)?;
            body = Decision::select(&body, &part, &Decision::boolean(false), meter)?;
        }
        let mut set = Vec::new();
        Decision::collect(
            &body,
            &mut set,
            &mut std::collections::BTreeSet::new(),
            meter,
        )?;
        let (levels, projected) = cad::project(set, self.variables.len(), meter)?;
        decisions.extend(projected);
        Kernel::new(at, meter).has_witness(&levels, &mut |kernel| Decision::holds(&body, kernel))
    }
}
#[cfg(test)]
mod tests {
    use filament_exact::Rational;

    use super::super::super::counterexample::TermLocus;
    use super::*;

    fn n(value: i64) -> Rational {
        crate::hybrid_replay::check::q(value)
    }

    fn copy_exp(exp: &Exp) -> Exp {
        let bounds = crate::hybrid_replay::HybridReplayBounds::unlimited();
        exp.copy(&HybridCheck::replay(&bounds))
            .expect("a fixture expression fits its bounds")
    }

    fn num(value: i64) -> Exp {
        Exp::Number(n(value))
    }

    fn time() -> Exp {
        Exp::Variable(2)
    }

    fn times(a: Exp, b: Exp) -> Exp {
        Exp::Arithmetic(
            ArithmeticOp::Mul,
            Box::new(a),
            Box::new(b),
            TermLocus::default(),
        )
    }

    fn plus(a: Exp, b: Exp) -> Exp {
        Exp::Arithmetic(
            ArithmeticOp::Add,
            Box::new(a),
            Box::new(b),
            TermLocus::default(),
        )
    }

    fn compare(op: CompareOp, a: Exp, b: Exp) -> Exp {
        Exp::Compare(op, Box::new(a), Box::new(b))
    }

    /// Whether the free variables `0` and `1` have a joint solution of
    /// `conjuncts` at `at`, and the polynomials the decision read; variable
    /// `2` is the instant itself.
    fn joint_at(conjuncts: Vec<Exp>, at: &ExactReal) -> (bool, Vec<Poly>) {
        let t = Poly::new(vec![n(0), n(1)]);
        let solution = [Poly::zero(), Poly::zero(), t];
        let env = Env {
            variables: &solution,
            captures: &[],
            activation: &solution,
        };
        let joint = Joint {
            variables: vec![0, 1],
            conjuncts,
        };
        let mut decisions = Vec::new();
        let meter_bounds = crate::hybrid_replay::HybridReplayBounds::unlimited();
        let mut meter = HybridCheck::replay(&meter_bounds);
        let found = joint
            .has_witness(&env, at, &mut decisions, &mut meter)
            .expect("an unmetered linear elimination");
        (found, decisions)
    }

    fn sqrt_two() -> ExactReal {
        let meter_bounds = crate::hybrid_replay::HybridReplayBounds::unlimited();
        let meter = HybridCheck::replay(&meter_bounds);
        Poly::new(vec![n(-2), n(0), n(1)])
            .roots_in(&n(1), &n(2), &meter)
            .expect("an unmetered isolation")
            .into_iter()
            .next()
            .expect("sqrt(2) is isolated in (1, 2)")
    }

    /// A coefficient `t` of the free variable `y0` is zero at `t = 0`: the
    /// condition `t * y0 >= 1` then states `1 <= 0` and has no solution, where
    /// it would vanish if a zero coefficient counted as a bound or dropped
    /// the condition; at `t = 1` it is `y0 >= 1`, which has one. The sign of
    /// the coefficient and of the remaining constant are read as decisions.
    #[test]
    fn a_zero_coefficient_leaves_its_constant_condition_to_decide() {
        let condition = compare(CompareOp::Ge, times(time(), Exp::Variable(0)), num(1));
        let (at_zero, read) = joint_at(vec![copy_exp(&condition)], &ExactReal::Rational(n(0)));
        assert!(!at_zero);
        assert!(read.contains(&Poly::new(vec![n(0), n(-1)])), "{read:?}");
        assert!(read.contains(&Poly::constant(n(1))), "{read:?}");
        let (at_one, _) = joint_at(vec![condition], &ExactReal::Rational(n(1)));
        assert!(at_one);
    }

    /// A strict and a non-strict condition on one variable combine strictly:
    /// `y0 >= 1` with `y0 < 1` has no solution, nor does `y0 > 1` with
    /// `y0 <= 1`, while `y0 >= 1` with `y0 <= 1` has one.
    #[test]
    fn a_strict_bound_makes_the_pairing_strict() {
        let y = || Exp::Variable(0);
        let at = ExactReal::Rational(n(0));
        let found = |first: CompareOp, second: CompareOp| {
            joint_at(
                vec![compare(first, y(), num(1)), compare(second, y(), num(1))],
                &at,
            )
            .0
        };
        assert!(!found(CompareOp::Ge, CompareOp::Lt));
        assert!(!found(CompareOp::Gt, CompareOp::Le));
        assert!(found(CompareOp::Ge, CompareOp::Le));
    }

    /// At the irrational instant `t = sqrt 2` the coefficient signs and the
    /// constants are read exactly: `y0 >= t`, `y1 >= t`, `y0 + y1 <= 2 t` is
    /// satisfied only at the point `y0 = y1 = t`, so `<` makes it
    /// unsatisfiable; `y0 >= t`, `y1 >= 1`, `y0 + y1 <= 3` needs `t + 1 <= 3`,
    /// true at `sqrt 2`, and `y0 + y1 <= 2` needs `t + 1 <= 2`, false there.
    #[test]
    fn elimination_at_an_irrational_instant_is_exact() {
        let at = sqrt_two();
        let sum = || plus(Exp::Variable(0), Exp::Variable(1));
        let both_at_least_t = || {
            vec![
                compare(CompareOp::Ge, Exp::Variable(0), time()),
                compare(CompareOp::Ge, Exp::Variable(1), time()),
            ]
        };
        let twice = || times(num(2), time());
        let mut closed = both_at_least_t();
        closed.push(compare(CompareOp::Le, sum(), twice()));
        let (found, read) = joint_at(closed, &at);
        assert!(found);
        assert!(!read.is_empty());
        let mut open = both_at_least_t();
        open.push(compare(CompareOp::Lt, sum(), twice()));
        assert!(!joint_at(open, &at).0);
        let bounds = |ceiling: i64| {
            vec![
                compare(CompareOp::Ge, Exp::Variable(0), time()),
                compare(CompareOp::Ge, Exp::Variable(1), num(1)),
                compare(CompareOp::Le, sum(), num(ceiling)),
            ]
        };
        assert!(joint_at(bounds(3), &at).0);
        assert!(!joint_at(bounds(2), &at).0);
    }
}

#[cfg(test)]
mod nonlinear_tests {
    use filament_exact::Rational;
    use fsl_replay_base::hybrid_replay::real::ExactRealExt as _;

    use super::super::super::counterexample::TermLocus;
    use super::*;
    use fsl_semantics::check::LogicOp;

    fn n(i: i64) -> Rational {
        crate::hybrid_replay::check::q(i)
    }
    fn copy_exp(exp: &Exp) -> Exp {
        let bounds = crate::hybrid_replay::HybridReplayBounds::unlimited();
        exp.copy(&HybridCheck::replay(&bounds))
            .expect("a fixture expression fits its bounds")
    }
    fn copy_parts(parts: &[Exp]) -> Vec<Exp> {
        parts.iter().map(copy_exp).collect()
    }
    fn q(i: i64) -> Exp {
        Exp::Number(n(i))
    }
    fn v(i: usize) -> Exp {
        Exp::Variable(i)
    }
    fn op(op: ArithmeticOp, a: Exp, b: Exp) -> Exp {
        Exp::Arithmetic(op, Box::new(a), Box::new(b), TermLocus::default())
    }
    fn mul(a: Exp, b: Exp) -> Exp {
        op(ArithmeticOp::Mul, a, b)
    }
    fn cmp(op: CompareOp, a: Exp, b: Exp) -> Exp {
        Exp::Compare(op, Box::new(a), Box::new(b))
    }
    fn logic(op: LogicOp, a: Exp, b: Exp) -> Exp {
        Exp::Logic(op, Box::new(a), Box::new(b))
    }
    fn run(
        parts: Vec<Exp>,
        dimensions: usize,
        at: &ExactReal,
        bound: u64,
    ) -> (Result<bool>, Vec<Poly>) {
        let mut variables = (0..dimensions).map(|_| Poly::zero()).collect::<Vec<_>>();
        variables.push(Poly::new(vec![n(0), n(1)]));
        let env = Env {
            variables: &variables,
            activation: &variables,
            captures: &[],
        };
        let joint = Joint {
            variables: (0..dimensions).collect(),
            conjuncts: parts,
        };
        let mut decisions = Vec::new();
        let bounds =
            crate::hybrid_replay::HybridReplayBounds::new(bound, filament_exact::Cancel::new());
        let meter = HybridCheck::replay(&bounds);
        let result = joint.has_witness(&env, at, &mut decisions, &meter);
        (result, decisions)
    }

    fn product_parts(dimensions: usize, comparison: CompareOp) -> Vec<Exp> {
        let mut parts = (0..dimensions)
            .map(|i| cmp(CompareOp::Ge, v(i), v(dimensions)))
            .collect::<Vec<_>>();
        let product = (1..dimensions).fold(v(0), |a, i| mul(a, v(i)));
        parts.push(cmp(comparison, mul(q(2), product), q(1)));
        parts
    }

    /// Trace: FR-450
    /// Positive lower bounds force the product minimum t^d. The analytical
    /// boundary is the positive root of 2t^d-1, including its exact section.
    #[ix_trace_rs::trace("FR-450")]
    #[test]
    fn cad_product_boundary_in_two_and_three_dimensions() {
        for dimensions in [2, 3] {
            let mut coefficients = vec![n(-1)];
            while coefficients.len() < dimensions {
                coefficients.push(n(0));
            }
            coefficients.push(n(2));
            let polynomial = Poly::new(coefficients);
            let meter_bounds = crate::hybrid_replay::HybridReplayBounds::unlimited();
            let meter = HybridCheck::replay(&meter_bounds);
            let at = polynomial
                .roots_in(&n(0), &n(1), &meter)
                .expect("an unmetered isolation")
                .into_iter()
                .next()
                .expect("one positive boundary");
            let closed = run(
                product_parts(dimensions, CompareOp::Le),
                dimensions,
                &at,
                u64::MAX,
            );
            assert_eq!(closed.0, Ok(true), "dimension {dimensions}");
            assert!(
                closed.1.iter().any(
                    |p| at.sign_of(p, &meter).expect("a sign") == Ordering::Equal
                        && p.degree().unwrap_or(0) > 0
                ),
                "projection must expose the irrational boundary"
            );
            assert_eq!(
                run(
                    product_parts(dimensions, CompareOp::Lt),
                    dimensions,
                    &at,
                    u64::MAX
                )
                .0,
                Ok(false)
            );
            assert_eq!(
                run(
                    product_parts(dimensions, CompareOp::Le),
                    dimensions,
                    &ExactReal::Rational(n(1)),
                    u64::MAX
                )
                .0,
                Ok(false)
            );
        }
    }

    /// Trace: FR-450
    #[ix_trace_rs::trace("FR-450")]
    #[test]
    fn cad_denominator_holes_and_short_circuit_branches() {
        let quotient = op(
            ArithmeticOp::Div,
            op(ArithmeticOp::Sub, v(0), v(1)),
            op(ArithmeticOp::Sub, v(0), v(1)),
        );
        let hole = cmp(CompareOp::Eq, v(0), v(1));
        let quotient_one = cmp(CompareOp::Eq, copy_exp(&quotient), q(1));
        let at = ExactReal::Rational(n(0));
        assert_eq!(
            run(
                vec![copy_exp(&hole), copy_exp(&quotient_one)],
                2,
                &at,
                u64::MAX
            )
            .0,
            Ok(false)
        );
        assert_eq!(
            run(
                vec![
                    copy_exp(&hole),
                    logic(LogicOp::Or, Exp::Boolean(true), copy_exp(&quotient_one))
                ],
                2,
                &at,
                u64::MAX
            )
            .0,
            Ok(true)
        );
        assert_eq!(
            run(
                vec![
                    copy_exp(&hole),
                    logic(LogicOp::Or, copy_exp(&quotient_one), Exp::Boolean(true))
                ],
                2,
                &at,
                u64::MAX
            )
            .0,
            Ok(false)
        );
        let branch = Exp::Conditional(
            Box::new(hole),
            Box::new(Exp::Boolean(true)),
            Box::new(quotient_one),
            TermLocus::default(),
        );
        assert_eq!(run(vec![branch], 2, &at, u64::MAX).0, Ok(true));
    }

    /// Trace: FR-450
    #[ix_trace_rs::trace("FR-450")]
    #[test]
    fn cad_step_bound_repeats_and_stops_one_visit_short() {
        let parts = product_parts(2, CompareOp::Le);
        let at = ExactReal::Rational(n(0));
        let first = run(copy_parts(&parts), 2, &at, u64::MAX);
        assert_eq!(first, run(copy_parts(&parts), 2, &at, u64::MAX));
        assert_eq!(first.0, Ok(true));
        let fit = (1..)
            .find(|&steps| run(copy_parts(&parts), 2, &at, steps).0.is_ok())
            .expect("some bound fits");
        assert!(matches!(
            run(parts, 2, &at, fit - 1).0,
            Err(HybridReplayRefusal::Stopped { .. })
        ));
    }

    /// Trace: FR-450
    #[ix_trace_rs::trace("FR-450")]
    #[test]
    fn cad_collects_late_branch_and_coefficient_only_time_boundaries() {
        let branch = logic(
            LogicOp::Or,
            logic(
                LogicOp::And,
                cmp(CompareOp::Lt, v(0), q(0)),
                cmp(CompareOp::Lt, v(2), q(0)),
            ),
            logic(
                LogicOp::And,
                cmp(CompareOp::Ge, v(0), q(0)),
                cmp(CompareOp::Gt, v(2), q(1)),
            ),
        );
        let parts = vec![branch, cmp(CompareOp::Eq, mul(v(0), v(1)), q(0))];
        let early = run(copy_parts(&parts), 2, &ExactReal::Rational(n(-1)), u64::MAX);
        assert_eq!(early.0, Ok(true));
        let meter_bounds = crate::hybrid_replay::HybridReplayBounds::unlimited();
        let meter = HybridCheck::replay(&meter_bounds);
        assert!(
            early.1.iter().any(|p| p.degree().unwrap_or(0) > 0
                && p.eval(&n(1), &meter).is_ok_and(|value| value.is_zero())),
            "the early negative witness must not hide the other branch's t=1 boundary"
        );
        assert_eq!(
            run(copy_parts(&parts), 2, &ExactReal::Rational(n(0)), u64::MAX).0,
            Ok(false)
        );
        assert_eq!(
            run(copy_parts(&parts), 2, &ExactReal::Rational(n(1)), u64::MAX).0,
            Ok(false)
        );
        assert_eq!(
            run(parts, 2, &ExactReal::Rational(n(2)), u64::MAX).0,
            Ok(true)
        );
    }

    /// Trace: FR-450
    #[ix_trace_rs::trace("FR-450")]
    #[test]
    fn cad_numeric_conditionals_negative_denominators_and_undefined_negation() {
        let hole = cmp(CompareOp::Eq, v(0), v(1));
        let division = op(ArithmeticOp::Div, v(1), op(ArithmeticOp::Sub, v(0), v(1)));
        let at = ExactReal::Rational(n(0));
        let conditional = Exp::Conditional(
            Box::new(copy_exp(&hole)),
            Box::new(q(1)),
            Box::new(copy_exp(&division)),
            TermLocus::default(),
        );
        let nested = Exp::Conditional(
            Box::new(Exp::Boolean(true)),
            Box::new(conditional),
            Box::new(copy_exp(&division)),
            TermLocus::default(),
        );
        assert_eq!(
            run(
                vec![copy_exp(&hole), cmp(CompareOp::Eq, nested, q(1))],
                2,
                &at,
                u64::MAX
            )
            .0,
            Ok(true)
        );
        let negative = vec![
            cmp(CompareOp::Eq, v(0), q(0)),
            cmp(CompareOp::Eq, v(1), q(1)),
            cmp(CompareOp::Lt, copy_exp(&division), q(0)),
        ];
        assert_eq!(run(negative, 2, &at, u64::MAX).0, Ok(true));
        let undefined = cmp(CompareOp::Eq, division, q(1));
        assert_eq!(
            run(
                vec![copy_exp(&hole), Exp::Not(Box::new(copy_exp(&undefined)))],
                2,
                &at,
                u64::MAX
            )
            .0,
            Ok(false)
        );
        assert_eq!(
            run(
                vec![
                    hole,
                    logic(LogicOp::Implies, Exp::Boolean(false), undefined)
                ],
                2,
                &at,
                u64::MAX
            )
            .0,
            Ok(true)
        );
    }
}

#[cfg(test)]
mod deep_tests {
    use ix_trace_rs::trace;

    use super::super::super::deep::{negate_chain, on_small_stack, DEPTH};
    use super::*;

    fn leaf() -> Node {
        Rc::new(Decision::Number(Fraction::of(Polynomial::constant(one()))))
    }

    /// A decision tree `depth` signs deep, each reading the constant `1`
    /// (always positive), ending in `end`.
    fn chain(depth: usize, end: Node) -> Node {
        let mut node = end;
        for _ in 0..depth {
            node = Rc::new(Decision::Sign {
                polynomial: Polynomial::constant(one()),
                less: Rc::new(Decision::Undefined),
                equal: Rc::new(Decision::Undefined),
                greater: node,
            });
        }
        node
    }

    /// TC-902: lowering a 100,000-deep term, then selecting over, combining,
    /// collecting and deciding a 100,000-deep decision tree, run on a 512 KiB
    /// stack, and the tree drops there.
    #[trace("TC-902", "FR-356-AC-5")]
    #[test]
    fn deep_terms_and_decision_trees_finish_on_a_small_stack() {
        on_small_stack(|| {
            let meter_bounds = crate::hybrid_replay::HybridReplayBounds::unlimited();
            let mut meter = HybridCheck::replay(&meter_bounds);
            let joint = Joint {
                variables: vec![0],
                conjuncts: Vec::new(),
            };
            let solution = [Poly::zero()];
            let env = Env {
                variables: &solution,
                captures: &[],
                activation: &solution,
            };
            // The lowering of -(-(... 1)) is the number it negates to.
            let lowered = joint
                .lower(&negate_chain(DEPTH), &env, &mut meter)
                .expect("the term lowers");
            assert!(matches!(lowered.as_ref(), Decision::Number(_)));

            let yes = Decision::boolean(true);
            let no = Decision::boolean(false);
            let tree = chain(DEPTH, yes.clone());
            let selected = Decision::select(&tree, &yes, &no, &mut meter).expect("select");
            let sum = Decision::binary(
                &chain(DEPTH, leaf()),
                &leaf(),
                Operation::Arithmetic(ArithmeticOp::Add),
                &mut meter,
            )
            .expect("binary");
            let mut set = Vec::new();
            Decision::collect(
                &selected,
                &mut set,
                &mut std::collections::BTreeSet::new(),
                &mut meter,
            )
            .expect("collect");
            assert_eq!(set.len(), 1);
            let at = ExactReal::Rational(zero());
            let mut kernel = Kernel::new(&at, &mut meter);
            assert!(Decision::holds(&selected, &mut kernel).expect("holds"));
            assert!(matches!(sum.as_ref(), Decision::Sign { .. }));
        });
    }
}
