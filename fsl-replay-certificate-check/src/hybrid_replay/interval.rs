// SPDX-License-Identifier: AGPL-3.0-or-later
//! Exact rational interval evaluation of an expanded hybrid expression, for
//! static replay (FR-450 "Static replay"): `Variable` over the state's
//! interval, `Constant` as a point, `Arithmetic` and `Negate` by exact
//! interval arithmetic, a division whose divisor contains 0 as the whole
//! line, `Compare` as definitely true, definitely false or undecided, each
//! comparison widened by the trace's `delta`, `Logic` and `Not` over those
//! three values, `Conditional` as the hull of the branches its condition
//! does not exclude, and a call by its checked body over the argument
//! intervals.

use std::cmp::Ordering;
use std::collections::BTreeMap;
use std::sync::Arc;

use filament_exact::Rational;
use fsl_semantics::check::{ArithmeticOp, CompareOp, LogicOp};

use super::expand::{Exp, Expander, RecursiveCall, ResultKind, ValueRange};
use super::poly::{one, sign};
use super::trace::zero;
use super::{HybridCheck, HybridReplayRefusal};

/// A closed interval of the reals, either end absent when unbounded.
#[derive(Debug, Eq, PartialEq)]
pub struct Interval {
    /// The lower end, absent when unbounded below.
    pub lower: Option<Rational>,
    /// The upper end, absent when unbounded above.
    pub upper: Option<Rational>,
}

/// A three-valued truth value.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum Tri {
    /// Definitely true.
    True,
    /// Definitely false.
    False,
    /// Neither.
    Unknown,
}

impl Tri {
    pub(crate) fn from_bool(value: bool) -> Self {
        if value {
            Self::True
        } else {
            Self::False
        }
    }

    pub(crate) fn not(self) -> Self {
        match self {
            Self::True => Self::False,
            Self::False => Self::True,
            Self::Unknown => Self::Unknown,
        }
    }

    pub(crate) fn and(self, other: Self) -> Self {
        match (self, other) {
            (Self::False, _) | (_, Self::False) => Self::False,
            (Self::True, Self::True) => Self::True,
            _ => Self::Unknown,
        }
    }

    pub(crate) fn or(self, other: Self) -> Self {
        self.not().and(other.not()).not()
    }
}

/// An interval value: a number in an interval, or a truth value.
#[derive(Debug, Eq, PartialEq)]
pub(crate) enum IValue {
    Number(Box<Interval>),
    Boolean(Tri),
}

impl IValue {
    /// A copy under the check's bounds and storage.
    pub(crate) fn copy(&self, meter: &HybridCheck<'_>) -> Result<Self, HybridReplayRefusal> {
        Ok(match self {
            Self::Number(interval) => Self::Number(Box::new(interval.copy(meter)?)),
            Self::Boolean(tri) => Self::Boolean(*tri),
        })
    }
}

/// An extended rational, for interval end products.
#[derive(Debug, Eq, PartialEq)]
enum Extended {
    NegativeInfinity,
    Finite(Rational),
    PositiveInfinity,
}

impl Extended {
    fn sign(&self) -> Ordering {
        match self {
            Self::NegativeInfinity => Ordering::Less,
            Self::Finite(q) => sign(q),
            Self::PositiveInfinity => Ordering::Greater,
        }
    }

    /// How `self` orders against `other`, under the check's bounds.
    fn compare(
        &self,
        other: &Self,
        meter: &HybridCheck<'_>,
    ) -> Result<Ordering, HybridReplayRefusal> {
        Ok(match (self, other) {
            (Self::Finite(a), Self::Finite(b)) => meter.compare(a, b)?,
            (Self::NegativeInfinity, Self::NegativeInfinity)
            | (Self::PositiveInfinity, Self::PositiveInfinity) => Ordering::Equal,
            (Self::NegativeInfinity, _) | (_, Self::PositiveInfinity) => Ordering::Less,
            (Self::PositiveInfinity, _) | (_, Self::NegativeInfinity) => Ordering::Greater,
        })
    }

    /// The finite end, copied; `None` for an infinite one.
    fn finite(&self, meter: &HybridCheck<'_>) -> Result<Option<Rational>, HybridReplayRefusal> {
        match self {
            Self::Finite(q) => meter.copy(q).map(Some),
            Self::NegativeInfinity | Self::PositiveInfinity => Ok(None),
        }
    }

    fn mul(&self, other: &Self, meter: &HybridCheck<'_>) -> Result<Self, HybridReplayRefusal> {
        match (self, other) {
            (Self::Finite(a), Self::Finite(b)) => Ok(Self::Finite(meter.mul(a, b)?)),
            // An infinite end times a zero end is 0 in interval end products.
            _ if self.sign() == Ordering::Equal || other.sign() == Ordering::Equal => {
                Ok(Self::Finite(zero()))
            }
            _ if self.sign() == other.sign() => Ok(Self::PositiveInfinity),
            _ => Ok(Self::NegativeInfinity),
        }
    }
}

/// The end `end` copied, or `infinite` when absent.
fn extended(
    end: Option<&Rational>,
    infinite: Extended,
    meter: &HybridCheck<'_>,
) -> Result<Extended, HybridReplayRefusal> {
    Ok(match end {
        Some(q) => Extended::Finite(meter.copy(q)?),
        None => infinite,
    })
}

/// An optional end copied under the check's bounds and storage.
fn copy_end(
    end: Option<&Rational>,
    meter: &HybridCheck<'_>,
) -> Result<Option<Rational>, HybridReplayRefusal> {
    end.map(|q| meter.copy(q)).transpose()
}

impl Interval {
    /// The one-point interval.
    ///
    /// # Errors
    ///
    /// A stop of the check while the second end is copied.
    pub fn point(value: Rational, meter: &HybridCheck<'_>) -> Result<Self, HybridReplayRefusal> {
        Ok(Self {
            lower: Some(meter.copy(&value)?),
            upper: Some(value),
        })
    }

    /// The whole line.
    pub fn whole() -> Self {
        Self {
            lower: None,
            upper: None,
        }
    }

    /// A copy under the check's bounds and storage.
    ///
    /// # Errors
    ///
    /// A stop of the check.
    pub fn copy(&self, meter: &HybridCheck<'_>) -> Result<Self, HybridReplayRefusal> {
        Ok(Self {
            lower: copy_end(self.lower.as_ref(), meter)?,
            upper: copy_end(self.upper.as_ref(), meter)?,
        })
    }

    pub(super) fn from_range(
        range: &ValueRange,
        meter: &HybridCheck<'_>,
    ) -> Result<Self, HybridReplayRefusal> {
        Ok(Self {
            lower: copy_end(range.lower.as_ref(), meter)?,
            upper: copy_end(range.upper.as_ref(), meter)?,
        })
    }

    /// The sum.
    ///
    /// # Errors
    ///
    /// A stop of the check.
    pub fn add(&self, other: &Self, meter: &HybridCheck<'_>) -> Result<Self, HybridReplayRefusal> {
        let both = |a: &Option<Rational>, b: &Option<Rational>| match (a, b) {
            (Some(a), Some(b)) => meter.add(a, b).map(Some),
            _ => Ok(None),
        };
        Ok(Self {
            lower: both(&self.lower, &other.lower)?,
            upper: both(&self.upper, &other.upper)?,
        })
    }

    /// The negation.
    ///
    /// # Errors
    ///
    /// A stop of the check.
    pub fn neg(&self, meter: &HybridCheck<'_>) -> Result<Self, HybridReplayRefusal> {
        let negate = |end: &Option<Rational>| end.as_ref().map(|q| meter.neg(q)).transpose();
        Ok(Self {
            lower: negate(&self.upper)?,
            upper: negate(&self.lower)?,
        })
    }

    /// The product.
    ///
    /// # Errors
    ///
    /// A stop of the check.
    pub fn mul(&self, other: &Self, meter: &HybridCheck<'_>) -> Result<Self, HybridReplayRefusal> {
        let low = |i: &Self| extended(i.lower.as_ref(), Extended::NegativeInfinity, meter);
        let high = |i: &Self| extended(i.upper.as_ref(), Extended::PositiveInfinity, meter);
        let products = [
            low(self)?.mul(&low(other)?, meter)?,
            low(self)?.mul(&high(other)?, meter)?,
            high(self)?.mul(&low(other)?, meter)?,
            high(self)?.mul(&high(other)?, meter)?,
        ];
        let (mut least, mut greatest) = (0, 0);
        for (i, product) in products.iter().enumerate().skip(1) {
            if product.compare(&products[least], meter)? == Ordering::Less {
                least = i;
            }
            if product.compare(&products[greatest], meter)? == Ordering::Greater {
                greatest = i;
            }
        }
        Ok(Self {
            lower: products[least].finite(meter)?,
            upper: products[greatest].finite(meter)?,
        })
    }

    /// Whether 0 lies in the interval.
    pub fn contains_zero(&self) -> bool {
        self.lower
            .as_ref()
            .is_none_or(|q| sign(q) != Ordering::Greater)
            && self
                .upper
                .as_ref()
                .is_none_or(|q| sign(q) != Ordering::Less)
    }

    /// The quotient, the whole line when the divisor contains 0.
    ///
    /// # Errors
    ///
    /// A stop of the check.
    pub fn div(
        &self,
        divisor: &Self,
        meter: &HybridCheck<'_>,
    ) -> Result<Self, HybridReplayRefusal> {
        if divisor.contains_zero() {
            return Ok(Self::whole());
        }
        // The reciprocal of an infinite end is 0.
        let reciprocal = |end: &Option<Rational>| -> Result<Option<Rational>, HybridReplayRefusal> {
            Ok(Some(match end {
                Some(q) => meter.div(&one(), q)?,
                None => zero(),
            }))
        };
        let inverse = Self {
            lower: reciprocal(&divisor.upper)?,
            upper: reciprocal(&divisor.lower)?,
        };
        self.mul(&inverse, meter)
    }

    /// The interval hull.
    ///
    /// # Errors
    ///
    /// A stop of the check.
    pub fn hull(&self, other: &Self, meter: &HybridCheck<'_>) -> Result<Self, HybridReplayRefusal> {
        let lower = match (&self.lower, &other.lower) {
            (Some(a), Some(b)) => Some(meter.min(a, b)?),
            _ => None,
        };
        let upper = match (&self.upper, &other.upper) {
            (Some(a), Some(b)) => Some(meter.max(a, b)?),
            _ => None,
        };
        Ok(Self { lower, upper })
    }

    /// The intersection, `None` when empty.
    ///
    /// # Errors
    ///
    /// A stop of the check.
    pub fn intersect(
        &self,
        other: &Self,
        meter: &HybridCheck<'_>,
    ) -> Result<Option<Self>, HybridReplayRefusal> {
        let lower = match (&self.lower, &other.lower) {
            (Some(a), Some(b)) => Some(meter.max(a, b)?),
            (a, b) => copy_end(a.as_ref().or(b.as_ref()), meter)?,
        };
        let upper = match (&self.upper, &other.upper) {
            (Some(a), Some(b)) => Some(meter.min(a, b)?),
            (a, b) => copy_end(a.as_ref().or(b.as_ref()), meter)?,
        };
        if let (Some(l), Some(u)) = (&lower, &upper) {
            if meter.compare(l, u)? == Ordering::Greater {
                return Ok(None);
            }
        }
        Ok(Some(Self { lower, upper }))
    }
}

/// `a op b`, widened by `delta >= 0` (FSpec FR-193 "Trace replay"): `a < b`
/// reads `a < b + delta`, `a = b` reads `|a - b| <= delta`, `>` and `>=`
/// likewise, and `a != b` holds whenever `delta > 0`.
///
/// # Errors
///
/// A stop of the check.
pub(crate) fn compare(
    op: CompareOp,
    a: &Interval,
    b: &Interval,
    delta: &Rational,
    meter: &HybridCheck<'_>,
) -> Result<Tri, HybridReplayRefusal> {
    let difference = a.add(&b.neg(meter)?, meter)?;
    let negative_delta = meter.neg(delta)?;
    let zero = zero();
    let below = |bound: &Option<Rational>, limit: &Rational, strict: bool| match bound {
        Some(q) => {
            let order = meter.compare(q, limit)?;
            Ok::<_, HybridReplayRefusal>(if strict {
                order == Ordering::Less
            } else {
                order != Ordering::Greater
            })
        }
        None => Ok(false),
    };
    let above = |bound: &Option<Rational>, limit: &Rational, strict: bool| match bound {
        Some(q) => {
            let order = meter.compare(q, limit)?;
            Ok::<_, HybridReplayRefusal>(if strict {
                order == Ordering::Greater
            } else {
                order != Ordering::Less
            })
        }
        None => Ok(false),
    };
    let (low, high) = (&difference.lower, &difference.upper);
    let decide = |holds: bool, fails: bool| {
        if holds {
            Tri::True
        } else if fails {
            Tri::False
        } else {
            Tri::Unknown
        }
    };
    Ok(match op {
        CompareOp::Lt => decide(below(high, delta, true)?, above(low, delta, false)?),
        CompareOp::Le => decide(below(high, delta, false)?, above(low, delta, true)?),
        CompareOp::Gt => decide(
            above(low, &negative_delta, true)?,
            below(high, &negative_delta, false)?,
        ),
        CompareOp::Ge => decide(
            above(low, &negative_delta, false)?,
            below(high, &negative_delta, true)?,
        ),
        CompareOp::Eq => decide(
            above(low, &negative_delta, false)? && below(high, delta, false)?,
            above(low, delta, true)? || below(high, &negative_delta, true)?,
        ),
        CompareOp::Ne => {
            if !delta.is_zero() {
                return Ok(Tri::True);
            }
            let point_zero = low.as_ref().is_some_and(Rational::is_zero)
                && high.as_ref().is_some_and(Rational::is_zero);
            decide(
                above(low, &zero, true)? || below(high, &zero, true)?,
                point_zero,
            )
        }
    })
}

/// A recursive body's undecided base case: the call takes its result range.
struct Undecided;

/// A pending interval-expression step. Recursive calls push their bodies on
/// this heap stack, so their depth does not consume the Rust call stack.
enum Work {
    Eval {
        exp: Box<Exp>,
        parameters: Arc<[IValue]>,
        in_recursive_body: bool,
    },
    Negate,
    Not,
    Ranged(Box<ValueRange>),
    BinaryLeft {
        op: Binary,
        right: Box<Exp>,
        parameters: Arc<[IValue]>,
        in_recursive_body: bool,
    },
    BinaryRight {
        op: Binary,
        left: IValue,
    },
    Conditional {
        yes: Box<Exp>,
        no: Box<Exp>,
        parameters: Arc<[IValue]>,
        in_recursive_body: bool,
    },
    ConditionalUnknownLeft {
        no: Box<Exp>,
        parameters: Arc<[IValue]>,
        in_recursive_body: bool,
    },
    ConditionalUnknownRight {
        yes: IValue,
    },
    RecursiveArguments {
        call: Box<RecursiveCall>,
        count: usize,
    },
    RecursiveResult {
        whole: IValue,
    },
}

#[derive(Clone, Copy)]
enum Binary {
    Arithmetic(ArithmeticOp),
    Compare(CompareOp),
    Logic(LogicOp),
}

/// Move a nested expression out of a node that has a `Drop`, leaving a leaf.
fn take(child: &mut Box<Exp>) -> Box<Exp> {
    std::mem::replace(child, Box::new(Exp::Boolean(false)))
}

fn number(value: IValue) -> Interval {
    match value {
        IValue::Number(interval) => *interval,
        IValue::Boolean(_) => Interval::whole(),
    }
}

fn truth(value: &IValue) -> Tri {
    match value {
        IValue::Boolean(tri) => *tri,
        IValue::Number(_) => Tri::Unknown,
    }
}

fn whole_result(
    result: &ResultKind,
    meter: &HybridCheck<'_>,
) -> Result<IValue, HybridReplayRefusal> {
    Ok(match result {
        ResultKind::Boolean => IValue::Boolean(Tri::Unknown),
        ResultKind::Number(range) => IValue::Number(Box::new(Interval::from_range(range, meter)?)),
    })
}

/// The interval evaluator over one state's enclosure.
pub(crate) struct IntervalEvaluator<'e, 'g, 'b> {
    expander: &'e mut Expander<'g>,
    meter: &'b HybridCheck<'b>,
    delta: Rational,
    bodies: BTreeMap<usize, Exp>,
}

impl<'e, 'g, 'b> IntervalEvaluator<'e, 'g, 'b> {
    pub(crate) fn new(
        expander: &'e mut Expander<'g>,
        delta: Rational,
        meter: &'b HybridCheck<'b>,
    ) -> Self {
        Self {
            expander,
            meter,
            delta,
            bodies: BTreeMap::new(),
        }
    }

    /// The value of `exp` over `variables`.
    pub(crate) fn evaluate(
        &mut self,
        exp: Exp,
        variables: &[Interval],
    ) -> Result<IValue, HybridReplayRefusal> {
        match self.value(exp, variables)? {
            Ok(value) => Ok(value),
            Err(Undecided) => Ok(IValue::Boolean(Tri::Unknown)),
        }
    }

    /// The truth value of a Boolean `exp` over `variables`.
    pub(crate) fn truth(
        &mut self,
        exp: Exp,
        variables: &[Interval],
    ) -> Result<Tri, HybridReplayRefusal> {
        Ok(match self.evaluate(exp, variables)? {
            IValue::Boolean(tri) => tri,
            IValue::Number(_) => Tri::Unknown,
        })
    }

    pub(crate) fn expand(
        &mut self,
        term: &fsl_semantics::check::HybridTerm,
    ) -> Result<Exp, HybridReplayRefusal> {
        self.expander.term(term, self.meter)
    }

    fn value(
        &mut self,
        exp: Exp,
        variables: &[Interval],
    ) -> Result<Result<IValue, Undecided>, HybridReplayRefusal> {
        let mut work = vec![Work::Eval {
            exp: Box::new(exp),
            parameters: Arc::from(Vec::new()),
            in_recursive_body: false,
        }];
        let mut values: Vec<Result<IValue, Undecided>> = Vec::new();
        while let Some(step) = work.pop() {
            match step {
                Work::Eval {
                    mut exp,
                    parameters,
                    in_recursive_body,
                } => {
                    self.meter.visit()?;
                    match &mut *exp {
                        Exp::Variable(i) => {
                            let interval = if in_recursive_body {
                                None
                            } else {
                                variables.get(*i)
                            };
                            values.push(Ok(IValue::Number(Box::new(match interval {
                                Some(interval) => interval.copy(self.meter)?,
                                None => Interval::whole(),
                            }))));
                        }
                        // Model expressions read no activation state.
                        Exp::Activation(_) | Exp::Capture(_) => {
                            values.push(Ok(IValue::Number(Box::new(Interval::whole()))));
                        }
                        Exp::Parameter(i) => values.push(Ok(match parameters.get(*i) {
                            Some(parameter) => parameter.copy(self.meter)?,
                            None => IValue::Number(Box::new(Interval::whole())),
                        })),
                        Exp::Number(value) => {
                            let value = self.meter.copy(value)?;
                            values.push(Ok(IValue::Number(Box::new(Interval::point(
                                value, self.meter,
                            )?))));
                        }
                        Exp::Boolean(value) => {
                            values.push(Ok(IValue::Boolean(Tri::from_bool(*value))));
                        }
                        Exp::Negate(a) => {
                            work.push(Work::Negate);
                            work.push(Work::Eval {
                                exp: take(a),
                                parameters,
                                in_recursive_body,
                            });
                        }
                        Exp::Not(a) => {
                            work.push(Work::Not);
                            work.push(Work::Eval {
                                exp: take(a),
                                parameters,
                                in_recursive_body,
                            });
                        }
                        Exp::Ranged { value, range, .. } => {
                            work.push(Work::Ranged(Box::new(range.copy(self.meter)?)));
                            work.push(Work::Eval {
                                exp: take(value),
                                parameters,
                                in_recursive_body,
                            });
                        }
                        Exp::Arithmetic(op, a, b, _) => {
                            work.push(Work::BinaryLeft {
                                op: Binary::Arithmetic(*op),
                                right: take(b),
                                parameters: parameters.clone(),
                                in_recursive_body,
                            });
                            work.push(Work::Eval {
                                exp: take(a),
                                parameters,
                                in_recursive_body,
                            });
                        }
                        Exp::Compare(op, a, b) => {
                            work.push(Work::BinaryLeft {
                                op: Binary::Compare(*op),
                                right: take(b),
                                parameters: parameters.clone(),
                                in_recursive_body,
                            });
                            work.push(Work::Eval {
                                exp: take(a),
                                parameters,
                                in_recursive_body,
                            });
                        }
                        Exp::Logic(op, a, b) => {
                            work.push(Work::BinaryLeft {
                                op: Binary::Logic(*op),
                                right: take(b),
                                parameters: parameters.clone(),
                                in_recursive_body,
                            });
                            work.push(Work::Eval {
                                exp: take(a),
                                parameters,
                                in_recursive_body,
                            });
                        }
                        Exp::Conditional(c, a, b, _) => {
                            work.push(Work::Conditional {
                                yes: take(a),
                                no: take(b),
                                parameters: parameters.clone(),
                                in_recursive_body,
                            });
                            work.push(Work::Eval {
                                exp: take(c),
                                parameters,
                                in_recursive_body,
                            });
                        }
                        Exp::Recursive(call) => {
                            let arguments = std::mem::take(&mut call.arguments);
                            let count = arguments.len();
                            work.push(Work::RecursiveArguments {
                                call: Box::new(call.copy(self.meter)?),
                                count,
                            });
                            for argument in arguments.into_iter().rev() {
                                work.push(Work::Eval {
                                    exp: Box::new(argument),
                                    parameters: parameters.clone(),
                                    in_recursive_body,
                                });
                            }
                        }
                    }
                }
                Work::Negate => {
                    let result = match values.pop().expect("operand is evaluated") {
                        Ok(v) => Ok(IValue::Number(Box::new(number(v).neg(self.meter)?))),
                        Err(undecided) => Err(undecided),
                    };
                    values.push(result);
                }
                Work::Not => {
                    let result = values
                        .pop()
                        .expect("operand is evaluated")
                        .map(|v| IValue::Boolean(truth(&v).not()));
                    values.push(result);
                }
                Work::Ranged(range) => {
                    let result = match values.pop().expect("operand is evaluated") {
                        Ok(IValue::Number(interval)) => Ok(IValue::Number(Box::new(
                            interval
                                .intersect(&Interval::from_range(&range, self.meter)?, self.meter)?
                                .unwrap_or_else(Interval::whole),
                        ))),
                        other => other,
                    };
                    values.push(result);
                }
                Work::BinaryLeft {
                    op,
                    right,
                    parameters,
                    in_recursive_body,
                } => match values.pop().expect("left operand is evaluated") {
                    Err(undecided) => values.push(Err(undecided)),
                    Ok(left) => {
                        let shortcut = match (op, truth(&left)) {
                            (Binary::Logic(LogicOp::And), Tri::False) => Some(Tri::False),
                            (Binary::Logic(LogicOp::Or), Tri::True)
                            | (Binary::Logic(LogicOp::Implies), Tri::False) => Some(Tri::True),
                            _ => None,
                        };
                        if let Some(result) = shortcut {
                            values.push(Ok(IValue::Boolean(result)));
                        } else {
                            work.push(Work::BinaryRight { op, left });
                            work.push(Work::Eval {
                                exp: right,
                                parameters,
                                in_recursive_body,
                            });
                        }
                    }
                },
                Work::BinaryRight { op, left } => {
                    let result = match values.pop().expect("right operand is evaluated") {
                        Err(undecided) => Err(undecided),
                        Ok(right) => Ok(match op {
                            Binary::Arithmetic(op) => {
                                let meter = self.meter;
                                let (a, b) = (number(left), number(right));
                                IValue::Number(Box::new(match op {
                                    ArithmeticOp::Add => a.add(&b, meter)?,
                                    ArithmeticOp::Sub => a.add(&b.neg(meter)?, meter)?,
                                    ArithmeticOp::Mul => a.mul(&b, meter)?,
                                    ArithmeticOp::Div => a.div(&b, meter)?,
                                }))
                            }
                            Binary::Compare(op) => IValue::Boolean(compare(
                                op,
                                &number(left),
                                &number(right),
                                &self.delta,
                                self.meter,
                            )?),
                            Binary::Logic(op) => {
                                let (a, b) = (truth(&left), truth(&right));
                                IValue::Boolean(match op {
                                    LogicOp::And => a.and(b),
                                    LogicOp::Or => a.or(b),
                                    LogicOp::Implies => a.not().or(b),
                                })
                            }
                        }),
                    };
                    values.push(result);
                }
                Work::Conditional {
                    yes,
                    no,
                    parameters,
                    in_recursive_body,
                } => match values.pop().expect("condition is evaluated") {
                    Err(undecided) => values.push(Err(undecided)),
                    Ok(condition) => match truth(&condition) {
                        Tri::True => work.push(Work::Eval {
                            exp: yes,
                            parameters,
                            in_recursive_body,
                        }),
                        Tri::False => work.push(Work::Eval {
                            exp: no,
                            parameters,
                            in_recursive_body,
                        }),
                        Tri::Unknown if in_recursive_body => values.push(Err(Undecided)),
                        Tri::Unknown => {
                            work.push(Work::ConditionalUnknownLeft {
                                no,
                                parameters: parameters.clone(),
                                in_recursive_body,
                            });
                            work.push(Work::Eval {
                                exp: yes,
                                parameters,
                                in_recursive_body,
                            });
                        }
                    },
                },
                Work::ConditionalUnknownLeft {
                    no,
                    parameters,
                    in_recursive_body,
                } => match values.pop().expect("first branch is evaluated") {
                    Err(undecided) => values.push(Err(undecided)),
                    Ok(yes) => {
                        work.push(Work::ConditionalUnknownRight { yes });
                        work.push(Work::Eval {
                            exp: no,
                            parameters,
                            in_recursive_body,
                        });
                    }
                },
                Work::ConditionalUnknownRight { yes } => {
                    let result = match values.pop().expect("second branch is evaluated") {
                        Err(undecided) => Err(undecided),
                        Ok(no) => Ok(match (yes, no) {
                            (IValue::Number(a), IValue::Number(b)) => {
                                IValue::Number(Box::new(a.hull(&b, self.meter)?))
                            }
                            (IValue::Boolean(a), IValue::Boolean(b)) if a == b => {
                                IValue::Boolean(a)
                            }
                            _ => IValue::Boolean(Tri::Unknown),
                        }),
                    };
                    values.push(result);
                }
                Work::RecursiveArguments { call, count } => {
                    let mut arguments = Vec::with_capacity(count);
                    let mut undecided = false;
                    for _ in 0..count {
                        match values.pop().expect("call argument is evaluated") {
                            Ok(value) => arguments.push(value),
                            Err(Undecided) => undecided = true,
                        }
                    }
                    if undecided {
                        values.push(Err(Undecided));
                        continue;
                    }
                    arguments.reverse();
                    let whole = whole_result(&call.result, self.meter)?;
                    let definite = call.measured.iter().zip(&arguments).all(|(measured, argument)| {
                        !measured
                            || matches!(argument, IValue::Number(interval) if matches!(&**interval, Interval { lower: Some(l), upper: Some(u) } if l == u))
                    });
                    if !definite {
                        values.push(Ok(whole));
                        continue;
                    }
                    self.meter.visit()?;
                    let function = call.function.get();
                    if !self.bodies.contains_key(&function) {
                        let parameters = (0..count).map(Exp::Parameter).collect();
                        let body = self.expander.body(
                            call.function,
                            parameters,
                            &call.locus,
                            self.meter,
                        )?;
                        self.bodies.insert(function, body);
                    }
                    let body = match self.bodies.get(&function) {
                        Some(body) => body.copy(self.meter)?,
                        None => Exp::Boolean(true),
                    };
                    work.push(Work::RecursiveResult { whole });
                    work.push(Work::Eval {
                        exp: Box::new(body),
                        parameters: Arc::from(arguments),
                        in_recursive_body: true,
                    });
                }
                Work::RecursiveResult { whole } => {
                    let result = match values.pop().expect("recursive body is evaluated") {
                        Err(Undecided) => whole,
                        Ok(IValue::Number(interval)) => match &whole {
                            IValue::Number(range) => IValue::Number(Box::new(
                                interval
                                    .intersect(range, self.meter)?
                                    .unwrap_or_else(Interval::whole),
                            )),
                            IValue::Boolean(_) => IValue::Number(interval),
                        },
                        Ok(boolean) => boolean,
                    };
                    values.push(Ok(result));
                }
            }
        }
        Ok(values.pop().expect("root expression is evaluated"))
    }
}
