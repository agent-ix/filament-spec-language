// SPDX-License-Identifier: AGPL-3.0-or-later
//! Sign-invariant cylindrical decomposition with rational projection and
//! triangular algebraic samples. Coordinates are ordered time, then reset
//! variables. Coefficients are never divided by algebraic values: specialized
//! signed pseudo-remainders and Sturm-Tarski queries reduce each sign to the
//! shorter, actual sample prefix, including reducible defining polynomials.
//!
//! Projection uses the full Collins reducta/coefficient/PSC family (Collins,
//! 1975, Theorem 5; also Viehmann/Kremer/Abraham, 2017, section 2.4).
//! Lifting uses the real-coefficient Sturm-Tarski theorem (Li/Passmore/Paulson,
//! <https://arxiv.org/abs/1506.08238>, Theorem 1), inductively on prefix length.
//! Each signed pseudo-remainder is a positive multiple of the negative
//! Euclidean remainder AFTER specialization, rather than a remainder in a
//! quotient by a possibly reducible defining polynomial. See Li/Paulson,
//! <https://www.cl.cam.ac.uk/~lp15/papers/Formath/LiRealAlgebraicNumbers.pdf>,
//! section 3.2, for the specialization and signed-remainder distinction.

use fsl_replay_base::hybrid_replay::real::ExactRealExt as _;
use std::cmp::Ordering;
use std::collections::BTreeMap;

use filament_exact::Rational;
use ix_trace_rs::implements;

use super::super::poly::{square_of_words, Poly};
use super::super::real::ExactReal;
use super::super::trace::zero;
use super::super::{HybridReplayMeter, HybridReplayRefusal};

type Result<T> = std::result::Result<T, HybridReplayRefusal>;

fn one() -> Rational {
    Rational::from_integer(1_i64.into())
}

/// Keep admission and materialization in that order even when the operation
/// allocates a dense result from sparse operands.
fn prepaid<T>(
    meter: &mut HybridReplayMeter,
    weight: u64,
    operation: impl FnOnce() -> T,
) -> Result<T> {
    meter.charge_by(weight)?;
    Ok(operation())
}

/// Rational arithmetic and comparisons can cross-multiply both operands.
/// Charge their combined word length before entering the operation.
fn rational_step<T>(
    meter: &mut HybridReplayMeter,
    operands: &[&Rational],
    operation: impl FnOnce() -> T,
) -> Result<T> {
    let words = operands
        .iter()
        .map(|q| 1 + q.max_part_bits() / 64)
        .fold(0, u64::saturating_add);
    prepaid(meter, square_of_words(words), operation)
}

/// Sparse rational polynomial. Trailing zero exponents and zero terms are
/// absent; coordinate zero is time. Missing coordinates have exponent zero.
#[derive(Clone, Debug, Eq, PartialEq)]
pub(super) struct Polynomial(BTreeMap<Vec<usize>, Rational>);

impl Polynomial {
    pub(super) fn constant(value: Rational) -> Self {
        if value.is_zero() {
            Self(BTreeMap::new())
        } else {
            Self(BTreeMap::from([(Vec::new(), value)]))
        }
    }

    pub(super) fn constant_sign(&self) -> Option<Ordering> {
        if self.0.keys().any(|powers| !powers.is_empty()) {
            return None;
        }
        Some(self.0.values().next().map_or(Ordering::Equal, |value| {
            if value.numerator().is_negative() {
                Ordering::Less
            } else {
                Ordering::Greater
            }
        }))
    }

    pub(super) fn variable(coordinate: usize) -> Self {
        let mut powers = vec![0; coordinate + 1];
        powers[coordinate] = 1;
        Self(BTreeMap::from([(powers, one())]))
    }

    pub(super) fn time(poly: &Poly) -> Self {
        Self(
            poly.coefficients()
                .iter()
                .enumerate()
                .filter(|(_, c)| !c.is_zero())
                .map(|(i, c)| (if i == 0 { vec![] } else { vec![i] }, c.clone()))
                .collect(),
        )
    }

    fn size(&self) -> u64 {
        self.0
            .iter()
            .map(|(powers, c)| {
                square_of_words(1 + c.max_part_bits() / 64)
                    .saturating_add(u64::try_from(powers.len()).unwrap_or(u64::MAX))
            })
            .fold(0, u64::saturating_add)
            .max(1)
    }

    fn degree(&self, coordinate: usize) -> Option<usize> {
        self.0
            .keys()
            .map(|p| p.get(coordinate).copied().unwrap_or(0))
            .max()
    }

    fn coefficient(&self, coordinate: usize, degree: usize) -> Self {
        Self(
            self.0
                .iter()
                .filter_map(|(powers, c)| {
                    if powers.get(coordinate).copied().unwrap_or(0) != degree {
                        return None;
                    }
                    let mut powers = powers.clone();
                    if let Some(power) = powers.get_mut(coordinate) {
                        *power = 0;
                    }
                    while powers.last() == Some(&0) {
                        powers.pop();
                    }
                    Some((powers, c.clone()))
                })
                .collect(),
        )
    }

    pub(super) fn add(&self, other: &Self, meter: &mut HybridReplayMeter) -> Result<Self> {
        meter.charge_by(self.size().saturating_add(other.size()))?;
        let mut terms = self.0.clone();
        for (powers, c) in &other.0 {
            let next = terms.get(powers).map_or_else(|| c.clone(), |a| a.add(c));
            if next.is_zero() {
                terms.remove(powers);
            } else {
                terms.insert(powers.clone(), next);
            }
        }
        Ok(Self(terms))
    }

    pub(super) fn neg(&self, meter: &mut HybridReplayMeter) -> Result<Self> {
        meter.charge_by(self.size())?;
        Ok(Self(
            self.0.iter().map(|(p, c)| (p.clone(), c.neg())).collect(),
        ))
    }

    pub(super) fn sub(&self, other: &Self, meter: &mut HybridReplayMeter) -> Result<Self> {
        self.add(&other.neg(meter)?, meter)
    }

    pub(super) fn mul(&self, other: &Self, meter: &mut HybridReplayMeter) -> Result<Self> {
        meter.charge_by(self.size().saturating_mul(other.size()))?;
        let mut terms = BTreeMap::<Vec<usize>, Rational>::new();
        for (a, ac) in &self.0 {
            for (b, bc) in &other.0 {
                let powers = (0..a.len().max(b.len()))
                    .map(|i| a.get(i).copied().unwrap_or(0) + b.get(i).copied().unwrap_or(0))
                    .collect::<Vec<_>>();
                let c = ac.mul(bc);
                let c = terms
                    .get(&powers)
                    .map_or_else(|| c.clone(), |old| old.add(&c));
                if c.is_zero() {
                    terms.remove(&powers);
                } else {
                    terms.insert(powers, c);
                }
            }
        }
        Ok(Self(terms))
    }

    fn derivative(&self, coordinate: usize, meter: &mut HybridReplayMeter) -> Result<Self> {
        meter.charge_by(self.size())?;
        Ok(Self(
            self.0
                .iter()
                .filter_map(|(p, c)| {
                    let degree = p.get(coordinate).copied().unwrap_or(0);
                    if degree == 0 {
                        return None;
                    }
                    let mut powers = p.clone();
                    powers[coordinate] -= 1;
                    while powers.last() == Some(&0) {
                        powers.pop();
                    }
                    Some((powers, c.mul(&Rational::from_integer(degree.into()))))
                })
                .collect(),
        ))
    }

    fn shifted(
        &self,
        coordinate: usize,
        degree: usize,
        meter: &mut HybridReplayMeter,
    ) -> Result<Self> {
        meter.charge_by(self.size())?;
        Ok(Self(
            self.0
                .iter()
                .map(|(p, c)| {
                    let mut powers = p.clone();
                    powers.resize(powers.len().max(coordinate + 1), 0);
                    powers[coordinate] += degree;
                    while powers.last() == Some(&0) {
                        powers.pop();
                    }
                    (powers, c.clone())
                })
                .collect(),
        ))
    }

    fn at(
        &self,
        coordinate: usize,
        value: &Rational,
        meter: &mut HybridReplayMeter,
    ) -> Result<Self> {
        let mut result = Self::constant(zero());
        for degree in (0..=self.degree(coordinate).unwrap_or(0)).rev() {
            meter.charge_by(self.size())?;
            result = result
                .mul(&Self::constant(value.clone()), meter)?
                .add(&self.coefficient(coordinate, degree), meter)?;
        }
        Ok(result)
    }

    /// Positive rational scaling keeps signs and limits rational content in
    /// pseudo-remainder sequences without any quotient-ring assumption.
    fn primitive(&self, meter: &mut HybridReplayMeter) -> Result<Self> {
        meter.charge_by(self.size())?;
        let mut gcd = zero();
        let mut lcm = one();
        for c in self.0.values() {
            gcd = Rational::from_integer(gcd.numerator().gcd(&c.numerator().abs()));
            let denominator = Rational::from_integer(c.denominator().clone());
            let shared = Rational::from_integer(lcm.numerator().gcd(denominator.numerator()));
            lcm = lcm
                .mul(&denominator)
                .div(&shared)
                .expect("a denominator gcd is nonzero");
        }
        match lcm.div(&gcd) {
            Some(factor) => self.mul(&Self::constant(factor), meter),
            None => Ok(self.clone()),
        }
    }

    fn univariate(&self, meter: &mut HybridReplayMeter) -> Result<Poly> {
        let degree = self.degree(0).unwrap_or(0);
        let mut coefficients = Vec::new();
        for i in 0..=degree {
            meter.charge_by(self.size())?;
            coefficients.push(
                self.0
                    .get(&if i == 0 { vec![] } else { vec![i] })
                    .cloned()
                    .unwrap_or_else(zero),
            );
        }
        Ok(Poly::new(coefficients))
    }
}

/// An isolated root is defined over all earlier coordinates, not an
/// independent algebraic number. The rational ends are not defining roots.
#[derive(Clone, Debug)]
struct Root {
    polynomial: Polynomial,
    low: Rational,
    high: Rational,
}

#[derive(Clone, Debug)]
enum Coordinate {
    Rational(Rational),
    Root(Root),
}

#[derive(Clone)]
enum Bound {
    Below,
    At(Rational),
    Above,
}

pub(super) struct Kernel<'a> {
    pub(super) time: &'a ExactReal,
    pub(super) meter: &'a mut HybridReplayMeter,
    prefix: Vec<Coordinate>,
}

/// Polynomial operands are borrowed from the query/prefix or shared only
/// while both a suspended continuation and its child need an intermediate.
#[derive(Clone)]
enum PolynomialArg<'p> {
    Borrowed(&'p Polynomial),
    Owned(std::rc::Rc<Polynomial>),
}

impl PolynomialArg<'_> {
    fn owned(polynomial: Polynomial) -> Self {
        Self::Owned(std::rc::Rc::new(polynomial))
    }
}

impl AsRef<Polynomial> for PolynomialArg<'_> {
    fn as_ref(&self) -> &Polynomial {
        match self {
            Self::Borrowed(polynomial) => polynomial,
            Self::Owned(polynomial) => polynomial,
        }
    }
}

#[derive(Clone, Copy)]
enum Endpoint<'p> {
    Below,
    At(&'p Rational),
    Above,
}

impl<'p> Endpoint<'p> {
    fn of(bound: &'p Bound) -> Self {
        match bound {
            Bound::Below => Self::Below,
            Bound::At(value) => Self::At(value),
            Bound::Above => Self::Above,
        }
    }
}

#[derive(Clone, Copy)]
struct Ends<'p> {
    low: Endpoint<'p>,
    high: Endpoint<'p>,
}

struct Remainder<'p> {
    divisor: PolynomialArg<'p>,
    lead: std::rc::Rc<Polynomial>,
    coordinate: usize,
    degree: usize,
    negative: bool,
    odd: bool,
}

struct Variation<'p> {
    sequence: Vec<std::rc::Rc<Polynomial>>,
    coordinate: usize,
    ends: Ends<'p>,
    index: usize,
    previous: Ordering,
    changes: i64,
    low: Option<i64>,
}

enum Query<'p> {
    Sign(PolynomialArg<'p>, usize),
    Trim(PolynomialArg<'p>, usize),
    TrimNext(Polynomial, usize),
    SignAt(PolynomialArg<'p>, usize, Endpoint<'p>),
    Remainder(PolynomialArg<'p>, PolynomialArg<'p>, usize),
    RemainderNext(Polynomial, Remainder<'p>),
    Tarski(PolynomialArg<'p>, PolynomialArg<'p>, usize, Ends<'p>),
    Sequence(Vec<std::rc::Rc<Polynomial>>, usize, Ends<'p>),
    Variation(Variation<'p>),
}

enum QueryValue {
    Sign(Ordering),
    Polynomial(Polynomial),
    Number(i64),
}

impl QueryValue {
    fn sign(self) -> Ordering {
        match self {
            Self::Sign(sign) => sign,
            Self::Polynomial(_) | Self::Number(_) => {
                unreachable!("a sign continuation receives a sign")
            }
        }
    }

    fn polynomial(self) -> Polynomial {
        match self {
            Self::Polynomial(polynomial) => polynomial,
            Self::Sign(_) | Self::Number(_) => {
                unreachable!("a polynomial continuation receives a polynomial")
            }
        }
    }

    fn number(self) -> i64 {
        match self {
            Self::Number(number) => number,
            Self::Sign(_) | Self::Polynomial(_) => {
                unreachable!("a Tarski continuation receives a variation difference")
            }
        }
    }
}

enum Resume<'p> {
    RootSign,
    Trim(Polynomial, usize, usize),
    ReverseSign,
    RemainderStart(PolynomialArg<'p>, usize),
    RemainderLead(Polynomial, Remainder<'p>),
    RemainderTrim(Remainder<'p>),
    TarskiStart(PolynomialArg<'p>, usize, Ends<'p>),
    TarskiSecond(std::rc::Rc<Polynomial>, usize, Ends<'p>),
    TarskiRemainder(Vec<std::rc::Rc<Polynomial>>, usize, Ends<'p>),
    Variation(Variation<'p>),
}

enum QueryStep<'p> {
    Call(Query<'p>),
    Return(QueryValue),
}

/// The five sign-query bodies suspend at exactly their former recursive
/// calls. Prefix roots stay borrowed; only live parent/child intermediates
/// share a polynomial. Polynomial storage itself has no recursive owners.
#[implements("FR-450-AC-20")]
fn run_query<'p>(
    time: &ExactReal,
    prefix: &'p [Coordinate],
    meter: &mut HybridReplayMeter,
    query: Query<'p>,
) -> Result<QueryValue> {
    use std::rc::Rc;

    let mut pending = Vec::new();
    let mut step = QueryStep::Call(query);
    loop {
        step = match step {
            QueryStep::Call(query) => match query {
                Query::Sign(mut polynomial, mut depth) => loop {
                    let p = polynomial.as_ref();
                    meter.charge_by(p.size())?;
                    if p.0.is_empty() {
                        break QueryStep::Return(QueryValue::Sign(Ordering::Equal));
                    }
                    if depth == 0 {
                        let p = p.univariate(meter)?;
                        let sign = time.sign_with(&p, &mut |weight| meter.charge_by(weight))?;
                        break QueryStep::Return(QueryValue::Sign(sign));
                    }
                    if p.degree(depth) == Some(0) {
                        depth -= 1;
                        continue;
                    }
                    match &prefix[depth - 1] {
                        Coordinate::Rational(value) => {
                            polynomial = PolynomialArg::owned(p.at(depth, value, meter)?);
                            depth -= 1;
                        }
                        Coordinate::Root(root) => {
                            pending.push(Resume::RootSign);
                            break QueryStep::Call(Query::Tarski(
                                PolynomialArg::Borrowed(&root.polynomial),
                                polynomial,
                                depth,
                                Ends {
                                    low: Endpoint::At(&root.low),
                                    high: Endpoint::At(&root.high),
                                },
                            ));
                        }
                    }
                },
                Query::Trim(polynomial, coordinate) => {
                    QueryStep::Call(Query::TrimNext(polynomial.as_ref().clone(), coordinate))
                }
                Query::TrimNext(polynomial, coordinate) => {
                    if let Some(degree) = polynomial.degree(coordinate) {
                        meter.charge_by(polynomial.size())?;
                        let coefficient = polynomial.coefficient(coordinate, degree);
                        pending.push(Resume::Trim(polynomial, coordinate, degree));
                        QueryStep::Call(Query::Sign(
                            PolynomialArg::owned(coefficient),
                            coordinate - 1,
                        ))
                    } else {
                        QueryStep::Return(QueryValue::Polynomial(polynomial.primitive(meter)?))
                    }
                }
                Query::SignAt(polynomial, coordinate, bound) => match bound {
                    Endpoint::At(value) => QueryStep::Call(Query::Sign(
                        PolynomialArg::owned(polynomial.as_ref().at(coordinate, value, meter)?),
                        coordinate - 1,
                    )),
                    Endpoint::Below | Endpoint::Above => {
                        if let Some(degree) = polynomial.as_ref().degree(coordinate) {
                            if matches!(bound, Endpoint::Below) && degree % 2 == 1 {
                                pending.push(Resume::ReverseSign);
                            }
                            QueryStep::Call(Query::Sign(
                                PolynomialArg::owned(
                                    polynomial.as_ref().coefficient(coordinate, degree),
                                ),
                                coordinate - 1,
                            ))
                        } else {
                            QueryStep::Return(QueryValue::Sign(Ordering::Equal))
                        }
                    }
                },
                Query::Remainder(a, b, coordinate) => {
                    pending.push(Resume::RemainderStart(b, coordinate));
                    QueryStep::Call(Query::Trim(a, coordinate))
                }
                Query::RemainderNext(remainder, state) => {
                    if let Some(top) = remainder
                        .degree(state.coordinate)
                        .filter(|top| *top >= state.degree)
                    {
                        let divisor = state.divisor.as_ref();
                        meter.charge_by(remainder.size().saturating_mul(divisor.size()))?;
                        let factor = remainder.coefficient(state.coordinate, top);
                        let subtrahend = divisor
                            .shifted(state.coordinate, top - state.degree, meter)?
                            .mul(&factor, meter)?;
                        let next = remainder.mul(&state.lead, meter)?.sub(&subtrahend, meter)?;
                        let coordinate = state.coordinate;
                        pending.push(Resume::RemainderTrim(state));
                        QueryStep::Call(Query::Trim(PolynomialArg::owned(next), coordinate))
                    } else if state.negative && state.odd {
                        QueryStep::Return(QueryValue::Polynomial(remainder))
                    } else {
                        QueryStep::Return(QueryValue::Polynomial(remainder.neg(meter)?))
                    }
                }
                Query::Tarski(p, q, coordinate, ends) => {
                    meter.charge_by(p.as_ref().size().saturating_mul(q.as_ref().size()))?;
                    pending.push(Resume::TarskiStart(q, coordinate, ends));
                    QueryStep::Call(Query::Trim(p, coordinate))
                }
                Query::Sequence(sequence, coordinate, ends) => {
                    if sequence.len() > 1 {
                        let len = sequence.len();
                        let a = PolynomialArg::Owned(Rc::clone(&sequence[len - 2]));
                        let b = PolynomialArg::Owned(Rc::clone(&sequence[len - 1]));
                        pending.push(Resume::TarskiRemainder(sequence, coordinate, ends));
                        QueryStep::Call(Query::Remainder(a, b, coordinate))
                    } else {
                        QueryStep::Call(Query::Variation(Variation {
                            sequence,
                            coordinate,
                            ends,
                            index: 0,
                            previous: Ordering::Equal,
                            changes: 0,
                            low: None,
                        }))
                    }
                }
                Query::Variation(mut state) => {
                    if let Some(polynomial) = state.sequence.get(state.index) {
                        let polynomial = PolynomialArg::Owned(Rc::clone(polynomial));
                        let endpoint = if state.low.is_some() {
                            state.ends.high
                        } else {
                            state.ends.low
                        };
                        let coordinate = state.coordinate;
                        pending.push(Resume::Variation(state));
                        QueryStep::Call(Query::SignAt(polynomial, coordinate, endpoint))
                    } else if let Some(low) = state.low {
                        QueryStep::Return(QueryValue::Number(low - state.changes))
                    } else {
                        state.low = Some(state.changes);
                        state.index = 0;
                        state.previous = Ordering::Equal;
                        state.changes = 0;
                        QueryStep::Call(Query::Variation(state))
                    }
                }
            },
            QueryStep::Return(value) => {
                let Some(resume) = pending.pop() else {
                    return Ok(value);
                };
                match resume {
                    Resume::RootSign => QueryStep::Return(QueryValue::Sign(value.number().cmp(&0))),
                    Resume::ReverseSign => {
                        QueryStep::Return(QueryValue::Sign(value.sign().reverse()))
                    }
                    Resume::Trim(mut polynomial, coordinate, degree) => {
                        if value.sign() == Ordering::Equal {
                            polynomial.0.retain(|powers, _| {
                                powers.get(coordinate).copied().unwrap_or(0) != degree
                            });
                            QueryStep::Call(Query::TrimNext(polynomial, coordinate))
                        } else {
                            QueryStep::Return(QueryValue::Polynomial(polynomial.primitive(meter)?))
                        }
                    }
                    Resume::RemainderStart(divisor, coordinate) => {
                        let remainder = value.polynomial();
                        let degree = divisor
                            .as_ref()
                            .degree(coordinate)
                            .expect("a PRS divisor is nonzero");
                        let lead = Rc::new(divisor.as_ref().coefficient(coordinate, degree));
                        let sign = PolynomialArg::Owned(Rc::clone(&lead));
                        pending.push(Resume::RemainderLead(
                            remainder,
                            Remainder {
                                divisor,
                                lead,
                                coordinate,
                                degree,
                                negative: false,
                                odd: false,
                            },
                        ));
                        QueryStep::Call(Query::Sign(sign, coordinate - 1))
                    }
                    Resume::RemainderLead(remainder, mut state) => {
                        state.negative = value.sign() == Ordering::Less;
                        QueryStep::Call(Query::RemainderNext(remainder, state))
                    }
                    Resume::RemainderTrim(mut state) => {
                        let remainder = value.polynomial();
                        state.odd = !state.odd;
                        QueryStep::Call(Query::RemainderNext(remainder, state))
                    }
                    Resume::TarskiStart(q, coordinate, ends) => {
                        let p = Rc::new(value.polynomial());
                        let second = p.derivative(coordinate, meter)?.mul(q.as_ref(), meter)?;
                        pending.push(Resume::TarskiSecond(p, coordinate, ends));
                        QueryStep::Call(Query::Trim(PolynomialArg::owned(second), coordinate))
                    }
                    Resume::TarskiSecond(p, coordinate, ends) => {
                        let second = value.polynomial();
                        let mut sequence = vec![p];
                        if !second.0.is_empty() {
                            sequence.push(Rc::new(second));
                        }
                        QueryStep::Call(Query::Sequence(sequence, coordinate, ends))
                    }
                    Resume::TarskiRemainder(mut sequence, coordinate, ends) => {
                        let next = value.polynomial();
                        if next.0.is_empty() {
                            QueryStep::Call(Query::Variation(Variation {
                                sequence,
                                coordinate,
                                ends,
                                index: 0,
                                previous: Ordering::Equal,
                                changes: 0,
                                low: None,
                            }))
                        } else {
                            sequence.push(Rc::new(next));
                            QueryStep::Call(Query::Sequence(sequence, coordinate, ends))
                        }
                    }
                    Resume::Variation(mut state) => {
                        let sign = value.sign();
                        if sign != Ordering::Equal {
                            if state.previous != Ordering::Equal && state.previous != sign {
                                state.changes += 1;
                            }
                            state.previous = sign;
                        }
                        state.index += 1;
                        QueryStep::Call(Query::Variation(state))
                    }
                }
            }
        };
    }
}

impl<'a> Kernel<'a> {
    pub(super) fn new(time: &'a ExactReal, meter: &'a mut HybridReplayMeter) -> Self {
        Self {
            time,
            meter,
            prefix: Vec::new(),
        }
    }

    pub(super) fn sign(&mut self, p: &Polynomial) -> Result<Ordering> {
        self.sign_over(p, self.prefix.len())
    }

    #[implements("FR-356-AC-5", "FR-450-AC-20")]
    fn sign_over(&mut self, p: &Polynomial, depth: usize) -> Result<Ordering> {
        run_query(
            self.time,
            &self.prefix,
            self.meter,
            Query::Sign(PolynomialArg::Borrowed(p), depth),
        )
        .map(QueryValue::sign)
    }

    /// Specialization can lower the degree at every remainder, and can
    /// nullify an entire fiber. Drop those coefficients before all degree,
    /// parity, leading-sign and infinity decisions.
    #[implements("FR-450-AC-20")]
    fn trimmed(&mut self, p: &Polynomial, coordinate: usize) -> Result<Polynomial> {
        run_query(
            self.time,
            &self.prefix,
            self.meter,
            Query::Trim(PolynomialArg::Borrowed(p), coordinate),
        )
        .map(QueryValue::polynomial)
    }

    #[implements("FR-450-AC-20")]
    fn sign_at(&mut self, p: &Polynomial, coordinate: usize, bound: &Bound) -> Result<Ordering> {
        run_query(
            self.time,
            &self.prefix,
            self.meter,
            Query::SignAt(PolynomialArg::Borrowed(p), coordinate, Endpoint::of(bound)),
        )
        .map(QueryValue::sign)
    }

    /// Positive multiple of the negative Euclidean remainder. Each actual
    /// cancellation multiplies by the specialized divisor lead; correct
    /// its sign using the ACTUAL number of steps, including degree drops.
    #[cfg(test)]
    fn negated_remainder(
        &mut self,
        a: &Polynomial,
        b: &Polynomial,
        coordinate: usize,
    ) -> Result<Polynomial> {
        run_query(
            self.time,
            &self.prefix,
            self.meter,
            Query::Remainder(
                PolynomialArg::Borrowed(a),
                PolynomialArg::Borrowed(b),
                coordinate,
            ),
        )
        .map(QueryValue::polynomial)
    }

    #[implements("FR-450-AC-20")]
    fn tarski(
        &mut self,
        p: &Polynomial,
        q: &Polynomial,
        coordinate: usize,
        low: &Bound,
        high: &Bound,
    ) -> Result<i64> {
        run_query(
            self.time,
            &self.prefix,
            self.meter,
            Query::Tarski(
                PolynomialArg::Borrowed(p),
                PolynomialArg::Borrowed(q),
                coordinate,
                Ends {
                    low: Endpoint::of(low),
                    high: Endpoint::of(high),
                },
            ),
        )
        .map(QueryValue::number)
    }

    fn count(
        &mut self,
        p: &Polynomial,
        coordinate: usize,
        low: &Bound,
        high: &Bound,
    ) -> Result<i64> {
        self.tarski(p, &Polynomial::constant(one()), coordinate, low, high)
    }

    fn nonroot_between(
        &mut self,
        p: &Polynomial,
        coordinate: usize,
        low: &Rational,
        high: &Rational,
    ) -> Result<Rational> {
        let width = rational_step(self.meter, &[high, low], || high.sub(low))?;
        // The candidate sequence converges to low and therefore eventually
        // avoids the finitely many roots. Its rational size is metered.
        let mut denominator = Rational::from_integer(2_i64.into());
        loop {
            self.meter.charge_by(
                p.size()
                    .saturating_add(square_of_words(1 + denominator.max_part_bits() / 64)),
            )?;
            let offset = rational_step(self.meter, &[&width, &denominator], || {
                width.div(&denominator).expect("a positive denominator")
            })?;
            let candidate = rational_step(self.meter, &[low, &offset], || low.add(&offset))?;
            if self.sign_at(p, coordinate, &Bound::At(candidate.clone()))? != Ordering::Equal {
                return Ok(candidate);
            }
            denominator = rational_step(self.meter, &[&denominator, &one()], || {
                denominator.add(&one())
            })?;
        }
    }

    fn roots(&mut self, p: &Polynomial, coordinate: usize) -> Result<Vec<Root>> {
        let p = self.trimmed(p, coordinate)?;
        if p.degree(coordinate).unwrap_or(0) == 0 {
            return Ok(Vec::new());
        }
        let total = self.count(&p, coordinate, &Bound::Below, &Bound::Above)?;
        let mut radius = one();
        let (low, high) = loop {
            self.meter.charge_by(
                p.size()
                    .saturating_add(square_of_words(1 + radius.max_part_bits() / 64)),
            )?;
            let low = rational_step(self.meter, &[&radius], || radius.neg())?;
            let high = radius.clone();
            if self.sign_at(&p, coordinate, &Bound::At(low.clone()))? != Ordering::Equal
                && self.sign_at(&p, coordinate, &Bound::At(high.clone()))? != Ordering::Equal
                && self.count(
                    &p,
                    coordinate,
                    &Bound::At(low.clone()),
                    &Bound::At(high.clone()),
                )? == total
            {
                break (low, high);
            }
            let two = Rational::from_integer(2_i64.into());
            radius = rational_step(self.meter, &[&radius, &two], || radius.mul(&two))?;
        };
        let mut pending = vec![(low, high, total)];
        let mut roots = Vec::new();
        while let Some((low, high, count)) = pending.pop() {
            self.meter.charge()?;
            match count {
                0 => {}
                1 => roots.push(Root {
                    polynomial: p.clone(),
                    low,
                    high,
                }),
                _ => {
                    let middle = self.nonroot_between(&p, coordinate, &low, &high)?;
                    let left = self.count(
                        &p,
                        coordinate,
                        &Bound::At(low.clone()),
                        &Bound::At(middle.clone()),
                    )?;
                    pending.push((middle.clone(), high, count - left));
                    pending.push((low, middle, left));
                }
            }
        }
        Ok(roots)
    }

    fn refine(&mut self, root: &mut Root, coordinate: usize) -> Result<()> {
        self.meter.charge_by(root.polynomial.size())?;
        let middle = self.nonroot_between(&root.polynomial, coordinate, &root.low, &root.high)?;
        if self.count(
            &root.polynomial,
            coordinate,
            &Bound::At(root.low.clone()),
            &Bound::At(middle.clone()),
        )? == 1
        {
            root.high = middle;
        } else {
            root.low = middle;
        }
        Ok(())
    }

    fn compare(&mut self, a: &Root, b: &Root, coordinate: usize) -> Result<Ordering> {
        let (mut a, mut b) = (a.clone(), b.clone());
        loop {
            self.meter
                .charge_by(a.polynomial.size().saturating_add(b.polynomial.size()))?;
            if rational_step(self.meter, &[&a.high, &b.low], || a.high <= b.low)? {
                return Ok(Ordering::Less);
            }
            if rational_step(self.meter, &[&b.high, &a.low], || b.high <= a.low)? {
                return Ok(Ordering::Greater);
            }
            if self.tarski(
                &a.polynomial,
                &b.polynomial,
                coordinate,
                &Bound::At(a.low.clone()),
                &Bound::At(a.high.clone()),
            )? == 0
            {
                if rational_step(self.meter, &[&a.low, &b.low, &a.high, &b.high], || {
                    a.low >= b.low && a.high <= b.high
                })? {
                    return Ok(Ordering::Equal);
                }
                self.refine(&mut a, coordinate)?;
            } else {
                self.refine(&mut a, coordinate)?;
                self.refine(&mut b, coordinate)?;
            }
        }
    }

    fn samples(&mut self, set: &[Polynomial], coordinate: usize) -> Result<Vec<Coordinate>> {
        let mut roots: Vec<Root> = Vec::new();
        for p in set {
            for root in self.roots(p, coordinate)? {
                let mut index = 0;
                let mut duplicate = false;
                while let Some(other) = roots.get(index) {
                    match self.compare(&root, other, coordinate)? {
                        Ordering::Equal => {
                            duplicate = true;
                            break;
                        }
                        Ordering::Less => break,
                        Ordering::Greater => index += 1,
                    }
                }
                if !duplicate {
                    roots.insert(index, root);
                }
            }
        }
        if roots.is_empty() {
            return Ok(vec![Coordinate::Rational(zero())]);
        }
        let mut samples = vec![Coordinate::Rational(
            self.sector(None, Some(&roots[0].low))?,
        )];
        for (i, root) in roots.iter().enumerate() {
            self.meter.charge()?;
            samples.push(Coordinate::Root(root.clone()));
            if let Some(next) = roots.get(i + 1) {
                let (mut a, mut b) = (root.clone(), next.clone());
                while rational_step(self.meter, &[&a.high, &b.low], || a.high > b.low)? {
                    self.refine(&mut a, coordinate)?;
                    self.refine(&mut b, coordinate)?;
                }
                samples.push(Coordinate::Rational(
                    self.sector(Some(&a.high), Some(&b.low))?,
                ));
            } else {
                samples.push(Coordinate::Rational(self.sector(Some(&root.high), None)?));
            }
        }
        Ok(samples)
    }

    /// A rational sector sample between finite ends, or one unit beyond a
    /// finite end. Each individual arithmetic step prepays its operands.
    fn sector(&mut self, low: Option<&Rational>, high: Option<&Rational>) -> Result<Rational> {
        match (low, high) {
            (Some(low), Some(high)) => {
                let sum = rational_step(self.meter, &[low, high], || low.add(high))?;
                let two = Rational::from_integer(2_i64.into());
                rational_step(self.meter, &[&sum, &two], || {
                    sum.div(&two).expect("two is nonzero")
                })
            }
            (Some(low), None) => rational_step(self.meter, &[low, &one()], || low.add(&one())),
            (None, Some(high)) => rational_step(self.meter, &[high, &one()], || high.sub(&one())),
            (None, None) => Ok(zero()),
        }
    }

    #[implements("FR-356-AC-5")]
    pub(super) fn has_witness(
        &mut self,
        levels: &[Vec<Polynomial>],
        predicate: &mut impl FnMut(&mut Self) -> Result<bool>,
    ) -> Result<bool> {
        let base = self.prefix.len();
        if base == levels.len() {
            return predicate(self);
        }
        // One frame per coordinate level: the samples still to try there.
        let mut frames = vec![self.samples(&levels[base], base + 1)?.into_iter()];
        while let Some(frame) = frames.last_mut() {
            let Some(sample) = frame.next() else {
                frames.pop();
                if !frames.is_empty() {
                    self.prefix.pop();
                }
                continue;
            };
            self.meter.charge()?;
            self.prefix.push(sample);
            if self.prefix.len() == levels.len() {
                let found = predicate(self)?;
                self.prefix.pop();
                if found {
                    self.prefix.truncate(base);
                    return Ok(true);
                }
            } else {
                let depth = self.prefix.len();
                frames.push(self.samples(&levels[depth], depth + 1)?.into_iter());
            }
        }
        Ok(false)
    }
}

/// Division-free determinant over the polynomial coefficient ring. Expansion
/// is expensive but complete; every minor and arithmetic operation is charged
/// before execution, so caller WorkUnits bound it without a degree cutoff.
#[implements("FR-356-AC-5")]
fn determinant(rows: &[Vec<Polynomial>], meter: &mut HybridReplayMeter) -> Result<Polynomial> {
    /// One expansion along a first row: the minors' determinants are folded
    /// in as the explicit stack returns them.
    struct Frame {
        rows: Vec<Vec<Polynomial>>,
        next: usize,
        value: Polynomial,
        waiting: Option<usize>,
    }
    enum Opened {
        Done(Polynomial),
        Open(Frame),
    }
    fn open(rows: Vec<Vec<Polynomial>>, meter: &mut HybridReplayMeter) -> Result<Opened> {
        meter.charge_by(
            rows.iter()
                .flatten()
                .map(Polynomial::size)
                .fold(1, u64::saturating_add),
        )?;
        if rows.is_empty() {
            return Ok(Opened::Done(Polynomial::constant(one())));
        }
        Ok(Opened::Open(Frame {
            rows,
            next: 0,
            value: Polynomial::constant(zero()),
            waiting: None,
        }))
    }
    let mut frames: Vec<Frame> = Vec::new();
    match open(rows.to_vec(), meter)? {
        Opened::Done(value) => return Ok(value),
        Opened::Open(frame) => frames.push(frame),
    }
    let mut returned: Option<Polynomial> = None;
    loop {
        let frame = frames.last_mut().expect("an open expansion");
        if let (Some(det), Some(column)) = (returned.take(), frame.waiting.take()) {
            let term = frame.rows[0][column].mul(&det, meter)?;
            frame.value = if column % 2 == 0 {
                frame.value.add(&term, meter)?
            } else {
                frame.value.sub(&term, meter)?
            };
        }
        let mut child = None;
        while frame.next < frame.rows[0].len() {
            let column = frame.next;
            frame.next += 1;
            if frame.rows[0][column].0.is_empty() {
                continue;
            }
            let weight = frame
                .rows
                .iter()
                .flatten()
                .map(Polynomial::size)
                .fold(1, u64::saturating_add);
            let minor = prepaid(meter, weight, || {
                frame.rows[1..]
                    .iter()
                    .map(|row| {
                        row.iter()
                            .enumerate()
                            .filter(|(i, _)| *i != column)
                            .map(|(_, p)| p.clone())
                            .collect()
                    })
                    .collect::<Vec<_>>()
            })?;
            child = Some((column, minor));
            break;
        }
        match child {
            Some((column, minor)) => {
                frame.waiting = Some(column);
                match open(minor, meter)? {
                    Opened::Done(value) => returned = Some(value),
                    Opened::Open(next) => frames.push(next),
                }
            }
            None => {
                let finished = frames.pop().expect("an open expansion");
                if frames.is_empty() {
                    return Ok(finished.value);
                }
                returned = Some(finished.value);
            }
        }
    }
}

fn principal_subresultant(
    a: &Polynomial,
    b: &Polynomial,
    coordinate: usize,
    order: usize,
    meter: &mut HybridReplayMeter,
) -> Result<Polynomial> {
    let rows = principal_subresultant_matrix(a, b, coordinate, order, meter)?;
    determinant(&rows, meter)
}

fn principal_subresultant_matrix(
    a: &Polynomial,
    b: &Polynomial,
    coordinate: usize,
    order: usize,
    meter: &mut HybridReplayMeter,
) -> Result<Vec<Vec<Polynomial>>> {
    let (m, n) = (
        a.degree(coordinate).unwrap_or(0),
        b.degree(coordinate).unwrap_or(0),
    );
    let size = m + n - 2 * order;
    let side = u64::try_from(size).unwrap_or(u64::MAX);
    let weight = a
        .size()
        .saturating_add(b.size())
        .saturating_mul(side.saturating_mul(side));
    // There are size squared Polynomial cells, including zero entries;
    // sparse input size alone cannot pay for this dense materialization.
    prepaid(meter, weight, || {
        let mut rows = Vec::new();
        for (shifts, p) in [(n - order, a), (m - order, b)] {
            for shift in (0..shifts).rev() {
                rows.push(
                    (0..size)
                        .map(|column| {
                            (m + n - order - 1 - column).checked_sub(shift).map_or_else(
                                || Polynomial::constant(zero()),
                                |power| p.coefficient(coordinate, power),
                            )
                        })
                        .collect(),
                );
            }
        }
        rows
    })
}

fn keep(set: &mut Vec<Polynomial>, p: Polynomial, meter: &mut HybridReplayMeter) -> Result<()> {
    let p = p.primitive(meter)?;
    if p.0.keys().all(Vec::is_empty) {
        return Ok(());
    }
    let negative =
        p.0.values()
            .next()
            .is_some_and(|c| c.numerator().is_negative());
    let p = if negative { p.neg(meter)? } else { p };
    meter.charge_by(
        p.size()
            .saturating_mul(u64::try_from(set.len()).unwrap_or(u64::MAX).max(1)),
    )?;
    if !set.contains(&p) {
        set.push(p);
    }
    Ok(())
}

/// Full Collins projection: every coefficient, all positive-degree reducta,
/// all derivative PSCs and all PSCs of distinct reductum pairs. In particular
/// coefficient-only constraints survive and nullified fibers are supported.
pub(super) fn project(
    mut set: Vec<Polynomial>,
    dimensions: usize,
    meter: &mut HybridReplayMeter,
) -> Result<(Vec<Vec<Polynomial>>, Vec<Poly>)> {
    let mut levels = vec![Vec::new(); dimensions];
    let mut time = Vec::new();
    for coordinate in (1..=dimensions).rev() {
        let mut unique = Vec::new();
        for p in set {
            keep(&mut unique, p, meter)?;
        }
        levels[coordinate - 1] = unique.clone();
        let mut projected = Vec::new();
        let mut reducta = Vec::new();
        for p in &unique {
            meter.charge_by(p.size())?;
            let mut reductum = p.clone();
            for degree in (0..=p.degree(coordinate).unwrap_or(0)).rev() {
                let coefficient = p.coefficient(coordinate, degree);
                // Retain the signed time coefficients read by elimination,
                // including constant decisions. Canonical scaling below is
                // only for projection deduplication, not their provenance.
                if coordinate == 1 {
                    let decision = coefficient.univariate(meter)?;
                    if !time.contains(&decision) {
                        time.push(decision);
                    }
                }
                keep(&mut projected, coefficient, meter)?;
                if degree > 0 && reductum.degree(coordinate) == Some(degree) {
                    keep(&mut reducta, reductum.clone(), meter)?;
                }
                reductum
                    .0
                    .retain(|powers, _| powers.get(coordinate).copied().unwrap_or(0) != degree);
            }
        }
        for h in &reducta {
            let derivative = h.derivative(coordinate, meter)?;
            for order in 0..derivative.degree(coordinate).unwrap_or(0) {
                keep(
                    &mut projected,
                    principal_subresultant(h, &derivative, coordinate, order, meter)?,
                    meter,
                )?;
            }
        }
        for (i, h) in reducta.iter().enumerate() {
            for g in &reducta[i + 1..] {
                for order in 0..h
                    .degree(coordinate)
                    .unwrap_or(0)
                    .min(g.degree(coordinate).unwrap_or(0))
                {
                    keep(
                        &mut projected,
                        principal_subresultant(h, g, coordinate, order, meter)?,
                        meter,
                    )?;
                }
            }
        }
        set = projected;
    }
    for p in &set {
        let decision = p.univariate(meter)?;
        if !time.contains(&decision) {
            time.push(decision);
        }
    }
    Ok((levels, time))
}

#[cfg(test)]
mod continuation_tests;

#[cfg(test)]
mod tests {
    use super::*;

    fn n(i: i64) -> Rational {
        Rational::from_integer(i.into())
    }
    fn c(i: i64) -> Polynomial {
        Polynomial::constant(n(i))
    }

    /// A denied prepaid operation must not enter its materialization or
    /// arithmetic closure, even when the operation would return an error.
    #[ix_trace_rs::trace("FR-450")]
    #[test]
    fn cad_denied_admission_never_enters_the_operation() {
        let mut entered = false;
        let mut meter = HybridReplayMeter::new(1);
        let result = prepaid(&mut meter, 201, || {
            entered = true;
            vec![c(1); 49]
        });
        assert!(matches!(
            result,
            Err(HybridReplayRefusal::ResourceExhausted { .. })
        ));
        assert!(!entered, "denial must precede matrix materialization");
        let mut entered = false;
        let low = n(1);
        let high = n(2);
        let result = rational_step(&mut HybridReplayMeter::new(0), &[&low, &high], || {
            entered = true;
            high.sub(&low)
        });
        assert!(matches!(
            result,
            Err(HybridReplayRefusal::ResourceExhausted { .. })
        ));
        assert!(!entered, "denial must precede endpoint arithmetic");
        assert_eq!(meter.consumed(), 0);
    }

    /// Sparse operands have one term each, but a degree-32 derivative pair
    /// needs 63^2 dense cells. A fixed 100-unit budget admits the old linear
    /// precharge (28 units) and denies the quadratic one before construction.
    #[ix_trace_rs::trace("FR-450")]
    #[test]
    fn cad_sparse_psc_matrix_denies_dense_construction_before_materialization() {
        let monomial = |degree: usize, coefficient: i64| {
            Polynomial(BTreeMap::from([(vec![0, degree], n(coefficient))]))
        };
        let (a, b) = (monomial(32, 1), monomial(31, 32));
        let mut meter = HybridReplayMeter::new(100);
        let result = principal_subresultant_matrix(&a, &b, 1, 0, &mut meter);
        assert!(matches!(
            result,
            Err(HybridReplayRefusal::ResourceExhausted { .. })
        ));
        assert_eq!(
            meter.consumed(),
            0,
            "the first admission must cover every dense cell"
        );

        // Each one-term operand costs 41 scalar words plus two exponent
        // words. A 7x7 matrix therefore prepays ceil(86*49/200)=22 units.
        let mut meter = HybridReplayMeter::new(22);
        let rows =
            principal_subresultant_matrix(&monomial(4, 1), &monomial(3, 4), 1, 0, &mut meter)
                .unwrap();
        assert_eq!(meter.consumed(), 22);
        assert_eq!(rows.len(), 7);
        assert!(rows.iter().all(|row| row.len() == 7));
        assert_eq!(rows[0][0], c(1));
        assert_eq!(rows[3][0], c(4));
    }

    /// The endpoints carry 4097-bit denominators. Their combined word
    /// count is 130, so subtraction alone costs ceil((130^2+40)/200)=85
    /// units, independently of subsequent sign or root work.
    #[ix_trace_rs::trace("FR-450")]
    #[test]
    fn cad_separator_and_sector_arithmetic_prepay_large_endpoint_operands() {
        let denominator = n(2).pow(&filament_exact::Integer::from(4096_i64)).unwrap();
        let low = n(1).div(&denominator).unwrap();
        let high = n(3).div(&denominator).unwrap();
        let time = ExactReal::Rational(n(0));
        let p = c(1);
        let mut denied = HybridReplayMeter::new(84);
        assert!(matches!(
            Kernel::new(&time, &mut denied).nonroot_between(&p, 1, &low, &high),
            Err(HybridReplayRefusal::ResourceExhausted { .. })
        ));
        assert_eq!(
            denied.consumed(),
            0,
            "endpoint subtraction must be the first admitted work"
        );
        let mut width_only = HybridReplayMeter::new(85);
        assert!(matches!(
            Kernel::new(&time, &mut width_only).nonroot_between(&p, 1, &low, &high),
            Err(HybridReplayRefusal::ResourceExhausted { .. })
        ));
        assert_eq!(
            width_only.consumed(),
            85,
            "the width charge cannot be dropped in favor of a later candidate charge"
        );

        for (lower, upper, budget) in [
            (Some(&low), Some(&high), 84),
            (Some(&low), None, 21),
            (None, Some(&high), 21),
        ] {
            let mut meter = HybridReplayMeter::new(budget);
            assert!(matches!(
                Kernel::new(&time, &mut meter).sector(lower, upper),
                Err(HybridReplayRefusal::ResourceExhausted { .. })
            ));
            assert_eq!(
                meter.consumed(),
                0,
                "sector endpoint arithmetic must prepay its operands"
            );
        }
        let mut small = HybridReplayMeter::new(100);
        assert_eq!(
            Kernel::new(&time, &mut small)
                .nonroot_between(&p, 1, &n(1), &n(3))
                .unwrap(),
            n(2)
        );
        assert!(
            small.consumed() < 85,
            "equal polynomial size does not make large endpoints cheap"
        );
    }
    fn square(p: &Polynomial, meter: &mut HybridReplayMeter) -> Polynomial {
        p.mul(p, meter).expect("unlimited algebra")
    }

    /// Trace: FR-450
    /// A reducible polynomial with repeated roots defines +sqrt(2).
    /// Specialization lowers degree three to one, and separately nullifies
    /// an entire fiber. The surviving root is exactly -1.
    #[ix_trace_rs::trace("FR-450")]
    #[test]
    fn cad_specialized_degree_and_nullified_fiber_are_decided_before_prs() {
        let time = ExactReal::Rational(n(0));
        let mut meter = HybridReplayMeter::new(u64::MAX);
        let x = Polynomial::variable(1);
        let y = Polynomial::variable(2);
        let vanishing = square(&x, &mut meter).sub(&c(2), &mut meter).unwrap();
        let reducible = square(&vanishing, &mut meter)
            .mul(&x.sub(&c(3), &mut meter).unwrap(), &mut meter)
            .unwrap();
        let fiber = vanishing.mul(&square(&y, &mut meter), &mut meter).unwrap();
        let lowered = fiber
            .mul(&y, &mut meter)
            .unwrap()
            .add(&y, &mut meter)
            .unwrap()
            .add(&c(1), &mut meter)
            .unwrap();
        let mut kernel = Kernel::new(&time, &mut meter);
        let roots = kernel.roots(&reducible, 1).unwrap();
        assert_eq!(roots.len(), 3, "-sqrt(2), sqrt(2), 3, each distinct");
        kernel.prefix.push(Coordinate::Root(roots[1].clone()));
        assert_eq!(kernel.sign(&x).unwrap(), Ordering::Greater);
        assert!(
            kernel.roots(&fiber, 2).unwrap().is_empty(),
            "identically zero fiber has no isolated roots"
        );
        let roots = kernel.roots(&lowered, 2).unwrap();
        assert_eq!(roots.len(), 1, "specialized fiber is y+1");
        kernel.prefix.push(Coordinate::Root(roots[0].clone()));
        let y_plus_one = y.add(&c(1), kernel.meter).unwrap();
        assert_eq!(kernel.sign(&y_plus_one).unwrap(), Ordering::Equal);
        assert_eq!(kernel.sign(&y).unwrap(), Ordering::Less);
    }

    /// Trace: FR-450
    /// The tower x=sqrt(2), y=sqrt(2+x) is correlated: y^2-x-2=0,
    /// and y^2-3=x-1>0. Neither root is represented by an unrelated field
    /// quotient. Negative leading coefficients exercise signed PRS parity.
    #[ix_trace_rs::trace("FR-450")]
    #[test]
    fn cad_correlated_algebraic_tower_preserves_signs_and_root_branches() {
        let time = ExactReal::Rational(n(0));
        let mut meter = HybridReplayMeter::new(u64::MAX);
        let x = Polynomial::variable(1);
        let y = Polynomial::variable(2);
        let p = square(&x, &mut meter).sub(&c(2), &mut meter).unwrap();
        let q = square(&y, &mut meter)
            .sub(&x, &mut meter)
            .unwrap()
            .sub(&c(2), &mut meter)
            .unwrap()
            .neg(&mut meter)
            .unwrap();
        let comparison = square(&y, &mut meter).sub(&c(3), &mut meter).unwrap();
        let mut kernel = Kernel::new(&time, &mut meter);
        let roots = kernel.roots(&p, 1).unwrap();
        assert_eq!(roots.len(), 2);
        kernel.prefix.push(Coordinate::Root(roots[1].clone()));
        let roots = kernel.roots(&q, 2).unwrap();
        assert_eq!(roots.len(), 2);
        for (root, sign) in roots.into_iter().zip([Ordering::Less, Ordering::Greater]) {
            kernel.prefix.push(Coordinate::Root(root));
            assert_eq!(kernel.sign(&q).unwrap(), Ordering::Equal);
            assert_eq!(kernel.sign(&y).unwrap(), sign);
            assert_eq!(kernel.sign(&comparison).unwrap(), Ordering::Greater);
            kernel.prefix.pop();
        }
    }

    /// Trace: FR-450
    /// Full reducta expose the discriminant even when the formal leading
    /// coefficient specializes to zero; coefficient-only x-constraints
    /// must survive elimination of y and then reach the time partition.
    #[ix_trace_rs::trace("FR-450")]
    #[test]
    fn cad_projection_carries_coefficients_and_lower_degree_discriminants() {
        let mut meter = HybridReplayMeter::new(u64::MAX);
        let t = Polynomial::variable(0);
        let x = Polynomial::variable(1);
        let y = Polynomial::variable(2);
        let y2 = square(&y, &mut meter);
        let y3 = y2.mul(&y, &mut meter).unwrap();
        let p = t
            .mul(&y3, &mut meter)
            .unwrap()
            .add(&y2, &mut meter)
            .unwrap()
            .add(&x, &mut meter)
            .unwrap();
        let fixed = x.sub(&t, &mut meter).unwrap();
        let (levels, time) = project(vec![p, fixed], 2, &mut meter).unwrap();
        assert!(levels[0].iter().any(|p| p.degree(1).unwrap_or(0) > 0));
        assert!(
            time.iter()
                .any(|p| p.degree().unwrap_or(0) > 0 && p.eval(&n(0)).is_zero()),
            "t=0 degree drop must remain a partition boundary"
        );
    }

    /// Trace: FR-450
    /// Analytic roots -2, 1, 3 independently determine every Tarski query.
    /// Changing leading sign and multiplicity must not change those sums.
    #[ix_trace_rs::trace("FR-450")]
    #[test]
    fn cad_signed_prs_matches_known_roots_with_both_parities_and_leading_signs() {
        let time = ExactReal::Rational(n(0));
        let mut meter = HybridReplayMeter::new(u64::MAX);
        let x = Polynomial::variable(1);
        let base = x
            .add(&c(2), &mut meter)
            .unwrap()
            .mul(&x.sub(&c(1), &mut meter).unwrap(), &mut meter)
            .unwrap()
            .mul(&x.sub(&c(3), &mut meter).unwrap(), &mut meter)
            .unwrap();
        let q = square(&x, &mut meter).sub(&c(4), &mut meter).unwrap();
        for repeated in [false, true] {
            let p = if repeated {
                square(&base, &mut meter)
            } else {
                base.clone()
            };
            for negative in [false, true] {
                let p = if negative {
                    p.neg(&mut meter).unwrap()
                } else {
                    p.clone()
                };
                let mut kernel = Kernel::new(&time, &mut meter);
                assert_eq!(
                    kernel.count(&p, 1, &Bound::Below, &Bound::Above).unwrap(),
                    3
                );
                for (low, high, expected) in [(-3, -1, 0), (0, 2, -1), (2, 4, 1)] {
                    assert_eq!(
                        kernel
                            .tarski(&p, &q, 1, &Bound::At(n(low)), &Bound::At(n(high)))
                            .unwrap(),
                        expected
                    );
                }
                assert_eq!(
                    kernel
                        .tarski(&p, &q, 1, &Bound::Below, &Bound::Above)
                        .unwrap(),
                    0
                );
            }
        }
    }
}

#[cfg(test)]
mod deep_tests {
    use ix_trace_rs::trace;

    use super::super::super::deep::{on_small_stack, on_stack, DEPTH, TIGHT_STACK};
    use super::*;

    /// TC-902: the sign of a polynomial over a 100,000-coordinate prefix,
    /// and the witness search over 100,000 levels, run on a 512 KiB stack.
    #[trace("TC-902", "FR-356-AC-5")]
    #[test]
    fn deep_coordinate_prefixes_finish_on_a_small_stack() {
        on_small_stack(|| {
            let time = ExactReal::Rational(Rational::from_integer(0_i64.into()));
            let mut meter = HybridReplayMeter::new(u64::MAX);
            let mut kernel = Kernel::new(&time, &mut meter);
            let one = Rational::from_integer(1_i64.into());
            kernel.prefix = vec![Coordinate::Rational(one.clone()); DEPTH];
            // The top coordinate itself, `x_DEPTH`, at 1.
            let mut powers = vec![0; DEPTH + 1];
            powers[DEPTH] = 1;
            let top = Polynomial(BTreeMap::from([(powers, one)]));
            assert_eq!(
                kernel.sign_over(&top, DEPTH).expect("a sign"),
                Ordering::Greater
            );
            kernel.prefix.clear();
            let levels = vec![Vec::new(); DEPTH];
            let found = kernel
                .has_witness(&levels, &mut |kernel| Ok(kernel.prefix.len() == DEPTH))
                .expect("a search");
            assert!(found);
            assert!(kernel.prefix.is_empty());
        });
    }

    /// TC-902: the determinant of a 400-square matrix with one nonzero entry
    /// in each first row expands 400 levels deep. The minors are copied at
    /// every level, so the depth is limited by cost; the stack is cut to
    /// `TIGHT_STACK` instead, which a recursive expansion overflows.
    #[trace("TC-902", "FR-356-AC-5")]
    #[test]
    fn a_deep_determinant_expansion_finishes_on_a_small_stack() {
        on_stack(TIGHT_STACK, || {
            let mut meter = HybridReplayMeter::new(u64::MAX);
            let size = 400;
            let two = Polynomial::constant(Rational::from_integer(2_i64.into()));
            let rows: Vec<Vec<Polynomial>> = (0..size)
                .map(|row| {
                    (0..size)
                        .map(|column| {
                            if row == column {
                                two.clone()
                            } else {
                                Polynomial::constant(zero())
                            }
                        })
                        .collect()
                })
                .collect();
            let value = determinant(&rows, &mut meter).expect("a determinant");
            assert_eq!(value.constant_sign(), Some(Ordering::Greater));
            let small: Vec<Vec<Polynomial>> = rows[..3].iter().map(|r| r[..3].to_vec()).collect();
            let eight = determinant(&small, &mut meter).expect("a determinant");
            assert_eq!(
                eight,
                Polynomial::constant(Rational::from_integer(8_i64.into()))
            );
        });
    }
}
