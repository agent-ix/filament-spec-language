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

use super::super::poly::{one, Poly};
use super::super::real::ExactReal;
use super::super::trace::zero;
use super::super::{HybridCheck, HybridReplayRefusal};

type Result<T> = std::result::Result<T, HybridReplayRefusal>;

/// Sparse rational polynomial. Trailing zero exponents and zero terms are
/// absent; coordinate zero is time. Missing coordinates have exponent zero.
#[derive(Debug, Eq, PartialEq)]
pub(super) struct Polynomial(BTreeMap<Vec<usize>, Rational>);

impl Polynomial {
    /// A copy under the check's bounds and storage.
    pub(super) fn copy(&self, meter: &HybridCheck<'_>) -> Result<Self> {
        let mut terms = BTreeMap::new();
        for (powers, c) in &self.0 {
            terms.insert(Self::copy_powers(powers, meter)?, meter.copy(c)?);
        }
        Ok(Self(terms))
    }

    fn copy_powers(powers: &[usize], meter: &HybridCheck<'_>) -> Result<Vec<usize>> {
        let mut copied = Vec::new();
        meter.growth(&mut copied, powers.len())?;
        for power in powers {
            meter.poll()?;
            copied.push(*power);
        }
        Ok(copied)
    }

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

    pub(super) fn time(poly: &Poly, meter: &HybridCheck<'_>) -> Result<Self> {
        let mut terms = BTreeMap::new();
        for (i, c) in poly.coefficients().iter().enumerate() {
            meter.poll()?;
            if !c.is_zero() {
                terms.insert(if i == 0 { vec![] } else { vec![i] }, meter.copy(c)?);
            }
        }
        Ok(Self(terms))
    }

    #[cfg(test)]
    fn degree(&self, coordinate: usize) -> Option<usize> {
        self.0
            .keys()
            .map(|p| p.get(coordinate).copied().unwrap_or(0))
            .max()
    }

    /// The degree under the check's cancellation and deadline bounds.
    fn degree_checked(&self, coordinate: usize, meter: &HybridCheck<'_>) -> Result<Option<usize>> {
        let mut degree = None;
        for powers in self.0.keys() {
            meter.poll()?;
            let current = powers.get(coordinate).copied().unwrap_or(0);
            degree = Some(degree.map_or(current, |known: usize| known.max(current)));
        }
        Ok(degree)
    }

    fn is_constant(&self, meter: &HybridCheck<'_>) -> Result<bool> {
        for powers in self.0.keys() {
            meter.poll()?;
            if !powers.is_empty() {
                return Ok(false);
            }
        }
        Ok(true)
    }

    fn coefficient(
        &self,
        coordinate: usize,
        degree: usize,
        meter: &HybridCheck<'_>,
    ) -> Result<Self> {
        let mut terms = BTreeMap::new();
        for (powers, c) in &self.0 {
            meter.poll()?;
            if powers.get(coordinate).copied().unwrap_or(0) != degree {
                continue;
            }
            let mut powers = Self::copy_powers(powers, meter)?;
            if let Some(power) = powers.get_mut(coordinate) {
                *power = 0;
            }
            while powers.last() == Some(&0) {
                meter.poll()?;
                powers.pop();
            }
            terms.insert(powers, meter.copy(c)?);
        }
        Ok(Self(terms))
    }

    fn without_degree(
        mut self,
        coordinate: usize,
        degree: usize,
        meter: &HybridCheck<'_>,
    ) -> Result<Self> {
        let mut remove = Vec::new();
        for powers in self.0.keys() {
            meter.poll()?;
            if powers.get(coordinate).copied().unwrap_or(0) == degree {
                meter.growth(&mut remove, 1)?;
                remove.push(Self::copy_powers(powers, meter)?);
            }
        }
        for powers in remove {
            meter.poll()?;
            self.0.remove(&powers);
        }
        Ok(self)
    }

    pub(super) fn add(&self, other: &Self, meter: &HybridCheck<'_>) -> Result<Self> {
        meter.poll()?;
        let mut terms = self.copy(meter)?.0;
        for (powers, c) in &other.0 {
            let next = match terms.get(powers) {
                Some(a) => meter.add(a, c)?,
                None => meter.copy(c)?,
            };
            if next.is_zero() {
                terms.remove(powers);
            } else {
                terms.insert(Self::copy_powers(powers, meter)?, next);
            }
        }
        Ok(Self(terms))
    }

    pub(super) fn neg(&self, meter: &HybridCheck<'_>) -> Result<Self> {
        meter.poll()?;
        let mut terms = BTreeMap::new();
        for (powers, coefficient) in &self.0 {
            terms.insert(Self::copy_powers(powers, meter)?, meter.neg(coefficient)?);
        }
        Ok(Self(terms))
    }

    pub(super) fn sub(&self, other: &Self, meter: &HybridCheck<'_>) -> Result<Self> {
        self.add(&other.neg(meter)?, meter)
    }

    pub(super) fn mul(&self, other: &Self, meter: &HybridCheck<'_>) -> Result<Self> {
        meter.poll()?;
        let mut terms = BTreeMap::<Vec<usize>, Rational>::new();
        for (a, ac) in &self.0 {
            for (b, bc) in &other.0 {
                let dimension = a.len().max(b.len());
                let mut powers = Vec::new();
                meter.growth(&mut powers, dimension)?;
                for i in 0..dimension {
                    meter.poll()?;
                    powers.push(a.get(i).copied().unwrap_or(0) + b.get(i).copied().unwrap_or(0));
                }
                let c = meter.mul(ac, bc)?;
                let c = match terms.get(&powers) {
                    Some(old) => meter.add(old, &c)?,
                    None => c,
                };
                if c.is_zero() {
                    terms.remove(&powers);
                } else {
                    terms.insert(powers, c);
                }
            }
        }
        Ok(Self(terms))
    }

    fn derivative(&self, coordinate: usize, meter: &HybridCheck<'_>) -> Result<Self> {
        meter.poll()?;
        let mut terms = BTreeMap::new();
        for (p, c) in &self.0 {
            meter.poll()?;
            let degree = p.get(coordinate).copied().unwrap_or(0);
            if degree == 0 {
                continue;
            }
            let mut powers = Self::copy_powers(p, meter)?;
            powers[coordinate] -= 1;
            while powers.last() == Some(&0) {
                meter.poll()?;
                powers.pop();
            }
            terms.insert(powers, meter.mul(c, &meter.rational_usize(degree)?)?);
        }
        Ok(Self(terms))
    }

    fn shifted(&self, coordinate: usize, degree: usize, meter: &HybridCheck<'_>) -> Result<Self> {
        meter.poll()?;
        let mut terms = BTreeMap::new();
        for (p, c) in &self.0 {
            let mut powers = Self::copy_powers(p, meter)?;
            let desired = powers.len().max(coordinate + 1);
            if desired > powers.len() {
                let missing = desired - powers.len();
                meter.growth(&mut powers, missing)?;
                while powers.len() < desired {
                    meter.poll()?;
                    powers.push(0);
                }
            }
            powers[coordinate] += degree;
            while powers.last() == Some(&0) {
                meter.poll()?;
                powers.pop();
            }
            terms.insert(powers, meter.copy(c)?);
        }
        Ok(Self(terms))
    }

    fn at(&self, coordinate: usize, value: &Rational, meter: &HybridCheck<'_>) -> Result<Self> {
        let mut result = Self::constant(zero());
        for degree in (0..=self.degree_checked(coordinate, meter)?.unwrap_or(0)).rev() {
            meter.poll()?;
            result = result
                .mul(&Self::constant(meter.copy(value)?), meter)?
                .add(&self.coefficient(coordinate, degree, meter)?, meter)?;
        }
        Ok(result)
    }

    /// Positive rational scaling keeps signs and limits rational content in
    /// pseudo-remainder sequences without any quotient-ring assumption.
    fn primitive(&self, meter: &HybridCheck<'_>) -> Result<Self> {
        meter.poll()?;
        match meter.primitive_factor(self.0.values())? {
            Some(factor) => self.mul(&Self::constant(factor), meter),
            None => self.copy(meter),
        }
    }

    fn univariate(&self, meter: &HybridCheck<'_>) -> Result<Poly> {
        let degree = self.degree_checked(0, meter)?.unwrap_or(0);
        let mut coefficients = Vec::new();
        for i in 0..=degree {
            meter.poll()?;
            coefficients.push(match self.0.get(&if i == 0 { vec![] } else { vec![i] }) {
                Some(c) => meter.copy(c)?,
                None => zero(),
            });
        }
        Ok(Poly::new(coefficients))
    }
}

/// An isolated root is defined over all earlier coordinates, not an
/// independent algebraic number. The rational ends are not defining roots.
#[derive(Debug)]
struct Root {
    polynomial: Polynomial,
    low: Rational,
    high: Rational,
}

impl Root {
    fn copy(&self, meter: &HybridCheck<'_>) -> Result<Self> {
        Ok(Self {
            polynomial: self.polynomial.copy(meter)?,
            low: meter.copy(&self.low)?,
            high: meter.copy(&self.high)?,
        })
    }
}

#[derive(Debug)]
enum Coordinate {
    Rational(Rational),
    Root(Root),
}

enum Bound<'a> {
    Below,
    At(&'a Rational),
    Above,
}

pub(super) struct Kernel<'a> {
    pub(super) time: &'a ExactReal,
    pub(super) meter: &'a HybridCheck<'a>,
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
    fn of(bound: &Bound<'p>) -> Self {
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
    meter: &HybridCheck<'_>,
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
                    meter.poll()?;
                    if p.0.is_empty() {
                        break QueryStep::Return(QueryValue::Sign(Ordering::Equal));
                    }
                    if depth == 0 {
                        let p = p.univariate(meter)?;
                        let sign = time.sign_of(&p, meter)?;
                        break QueryStep::Return(QueryValue::Sign(sign));
                    }
                    if p.degree_checked(depth, meter)? == Some(0) {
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
                Query::Trim(polynomial, coordinate) => QueryStep::Call(Query::TrimNext(
                    polynomial.as_ref().copy(meter)?,
                    coordinate,
                )),
                Query::TrimNext(polynomial, coordinate) => {
                    if let Some(degree) = polynomial.degree_checked(coordinate, meter)? {
                        meter.poll()?;
                        let coefficient = polynomial.coefficient(coordinate, degree, meter)?;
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
                        if let Some(degree) =
                            polynomial.as_ref().degree_checked(coordinate, meter)?
                        {
                            if matches!(bound, Endpoint::Below) && degree % 2 == 1 {
                                pending.push(Resume::ReverseSign);
                            }
                            QueryStep::Call(Query::Sign(
                                PolynomialArg::owned(
                                    polynomial.as_ref().coefficient(coordinate, degree, meter)?,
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
                        .degree_checked(state.coordinate, meter)?
                        .filter(|top| *top >= state.degree)
                    {
                        let divisor = state.divisor.as_ref();
                        meter.poll()?;
                        let factor = remainder.coefficient(state.coordinate, top, meter)?;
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
                    meter.poll()?;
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
                            polynomial = polynomial.without_degree(coordinate, degree, meter)?;
                            QueryStep::Call(Query::TrimNext(polynomial, coordinate))
                        } else {
                            QueryStep::Return(QueryValue::Polynomial(polynomial.primitive(meter)?))
                        }
                    }
                    Resume::RemainderStart(divisor, coordinate) => {
                        let remainder = value.polynomial();
                        let degree = divisor
                            .as_ref()
                            .degree_checked(coordinate, meter)?
                            .expect("a PRS divisor is nonzero");
                        let lead =
                            Rc::new(divisor.as_ref().coefficient(coordinate, degree, meter)?);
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
    pub(super) fn new(time: &'a ExactReal, meter: &'a HybridCheck<'a>) -> Self {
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
        let meter = self.meter;
        let width = meter.sub(high, low)?;
        // The candidate sequence converges to low and therefore eventually
        // avoids the finitely many roots. Its rational size is capped by the
        // coefficient bits.
        let mut denominator = meter.rational_i64(2)?;
        loop {
            meter.poll()?;
            let offset = meter.div(&width, &denominator)?;
            let candidate = meter.add(low, &offset)?;
            if self.sign_at(p, coordinate, &Bound::At(&candidate))? != Ordering::Equal {
                return Ok(candidate);
            }
            denominator = meter.add(&denominator, &one())?;
        }
    }

    fn roots(&mut self, p: &Polynomial, coordinate: usize) -> Result<Vec<Root>> {
        let p = self.trimmed(p, coordinate)?;
        if p.degree_checked(coordinate, self.meter)?.unwrap_or(0) == 0 {
            return Ok(Vec::new());
        }
        let total = self.count(&p, coordinate, &Bound::Below, &Bound::Above)?;
        let mut radius = one();
        let (low, high) = loop {
            self.meter.poll()?;
            let low = self.meter.neg(&radius)?;
            let high = self.meter.copy(&radius)?;
            if self.sign_at(&p, coordinate, &Bound::At(&low))? != Ordering::Equal
                && self.sign_at(&p, coordinate, &Bound::At(&high))? != Ordering::Equal
                && self.count(&p, coordinate, &Bound::At(&low), &Bound::At(&high))? == total
            {
                break (low, high);
            }
            let two = self.meter.rational_i64(2)?;
            radius = self.meter.mul(&radius, &two)?;
        };
        let mut pending = Vec::new();
        self.meter.growth(&mut pending, 1)?;
        pending.push((low, high, total));
        let mut roots = Vec::new();
        while let Some((low, high, count)) = pending.pop() {
            self.meter.visit()?;
            match count {
                0 => {}
                1 => {
                    self.meter.growth(&mut roots, 1)?;
                    roots.push(Root {
                        polynomial: p.copy(self.meter)?,
                        low,
                        high,
                    });
                }
                _ => {
                    let middle = self.nonroot_between(&p, coordinate, &low, &high)?;
                    let left = self.count(&p, coordinate, &Bound::At(&low), &Bound::At(&middle))?;
                    self.meter.growth(&mut pending, 2)?;
                    pending.push((self.meter.copy(&middle)?, high, count - left));
                    pending.push((low, middle, left));
                }
            }
        }
        Ok(roots)
    }

    fn refine(&mut self, root: &mut Root, coordinate: usize) -> Result<()> {
        self.meter.poll()?;
        let middle = self.nonroot_between(&root.polynomial, coordinate, &root.low, &root.high)?;
        if self.count(
            &root.polynomial,
            coordinate,
            &Bound::At(&root.low),
            &Bound::At(&middle),
        )? == 1
        {
            root.high = middle;
        } else {
            root.low = middle;
        }
        Ok(())
    }

    fn compare(&mut self, a: &Root, b: &Root, coordinate: usize) -> Result<Ordering> {
        let (mut a, mut b) = (a.copy(self.meter)?, b.copy(self.meter)?);
        loop {
            self.meter.poll()?;
            if self.meter.compare(&a.high, &b.low)? != Ordering::Greater {
                return Ok(Ordering::Less);
            }
            if self.meter.compare(&b.high, &a.low)? != Ordering::Greater {
                return Ok(Ordering::Greater);
            }
            if self.tarski(
                &a.polynomial,
                &b.polynomial,
                coordinate,
                &Bound::At(&a.low),
                &Bound::At(&a.high),
            )? == 0
            {
                if self.meter.compare(&a.low, &b.low)? != Ordering::Less
                    && self.meter.compare(&a.high, &b.high)? != Ordering::Greater
                {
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
                    self.meter.growth(&mut roots, 1)?;
                    roots.insert(index, root);
                }
            }
        }
        if roots.is_empty() {
            return Ok(vec![Coordinate::Rational(zero())]);
        }
        let mut samples = Vec::new();
        self.meter.growth(
            &mut samples,
            roots.len().saturating_mul(2).saturating_add(1),
        )?;
        samples.push(Coordinate::Rational(
            self.sector(None, Some(&roots[0].low))?,
        ));
        for (i, root) in roots.iter().enumerate() {
            self.meter.visit()?;
            samples.push(Coordinate::Root(root.copy(self.meter)?));
            if let Some(next) = roots.get(i + 1) {
                let (mut a, mut b) = (root.copy(self.meter)?, next.copy(self.meter)?);
                while self.meter.compare(&a.high, &b.low)? == Ordering::Greater {
                    self.meter.poll()?;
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
    /// finite end.
    fn sector(&mut self, low: Option<&Rational>, high: Option<&Rational>) -> Result<Rational> {
        let meter = self.meter;
        match (low, high) {
            (Some(low), Some(high)) => {
                let sum = meter.add(low, high)?;
                meter.div(&sum, &meter.rational_i64(2)?)
            }
            (Some(low), None) => meter.add(low, &one()),
            (None, Some(high)) => meter.sub(high, &one()),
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
            self.meter.visit()?;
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
/// is expensive but complete; every minor polls the caller's cancellation and
/// every arithmetic operation runs under the coefficient cap, so it needs no
/// degree cutoff.
#[implements("FR-356-AC-5")]
fn determinant(rows: &[Vec<Polynomial>], meter: &HybridCheck<'_>) -> Result<Polynomial> {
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
    fn open(rows: Vec<Vec<Polynomial>>, meter: &HybridCheck<'_>) -> Result<Opened> {
        meter.poll()?;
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
    let mut copied = Vec::new();
    meter.growth(&mut copied, rows.len())?;
    for row in rows {
        copied.push(copy_row(row, meter)?);
    }
    match open(copied, meter)? {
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
            meter.poll()?;
            let mut minor = Vec::new();
            meter.growth(&mut minor, frame.rows.len() - 1)?;
            for row in &frame.rows[1..] {
                let mut kept = Vec::new();
                meter.growth(&mut kept, row.len().saturating_sub(1))?;
                for (i, p) in row.iter().enumerate() {
                    if i != column {
                        kept.push(p.copy(meter)?);
                    }
                }
                minor.push(kept);
            }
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

/// A copy of `row`.
fn copy_row(row: &[Polynomial], meter: &HybridCheck<'_>) -> Result<Vec<Polynomial>> {
    let mut copied = Vec::new();
    meter.growth(&mut copied, row.len())?;
    for p in row {
        copied.push(p.copy(meter)?);
    }
    Ok(copied)
}

fn principal_subresultant(
    a: &Polynomial,
    b: &Polynomial,
    coordinate: usize,
    order: usize,
    meter: &HybridCheck<'_>,
) -> Result<Polynomial> {
    let rows = principal_subresultant_matrix(a, b, coordinate, order, meter)?;
    determinant(&rows, meter)
}

fn principal_subresultant_matrix(
    a: &Polynomial,
    b: &Polynomial,
    coordinate: usize,
    order: usize,
    meter: &HybridCheck<'_>,
) -> Result<Vec<Vec<Polynomial>>> {
    let (m, n) = (
        a.degree_checked(coordinate, meter)?.unwrap_or(0),
        b.degree_checked(coordinate, meter)?.unwrap_or(0),
    );
    let size = m + n - 2 * order;
    // There are size squared Polynomial cells, including zero entries; each
    // row polls before it is built.
    let mut rows = Vec::new();
    for (shifts, p) in [(n - order, a), (m - order, b)] {
        for shift in (0..shifts).rev() {
            meter.poll()?;
            let mut row = Vec::new();
            meter.growth(&mut row, size)?;
            for column in 0..size {
                row.push(match (m + n - order - 1 - column).checked_sub(shift) {
                    Some(power) => p.coefficient(coordinate, power, meter)?,
                    None => Polynomial::constant(zero()),
                });
            }
            meter.growth(&mut rows, 1)?;
            rows.push(row);
        }
    }
    Ok(rows)
}

fn keep(set: &mut Vec<Polynomial>, p: Polynomial, meter: &HybridCheck<'_>) -> Result<()> {
    let p = p.primitive(meter)?;
    if p.is_constant(meter)? {
        return Ok(());
    }
    let negative =
        p.0.values()
            .next()
            .is_some_and(|c| c.numerator().is_negative());
    let p = if negative { p.neg(meter)? } else { p };
    meter.poll()?;
    if !contains_checked(set, &p, meter)? {
        meter.growth(set, 1)?;
        set.push(p);
    }
    Ok(())
}

fn contains_checked<T: PartialEq>(
    values: &[T],
    value: &T,
    meter: &HybridCheck<'_>,
) -> Result<bool> {
    for existing in values {
        meter.poll()?;
        if existing == value {
            return Ok(true);
        }
    }
    Ok(false)
}

/// Full Collins projection: every coefficient, all positive-degree reducta,
/// all derivative PSCs and all PSCs of distinct reductum pairs. In particular
/// coefficient-only constraints survive and nullified fibers are supported.
pub(super) fn project(
    mut set: Vec<Polynomial>,
    dimensions: usize,
    meter: &HybridCheck<'_>,
) -> Result<(Vec<Vec<Polynomial>>, Vec<Poly>)> {
    let mut levels: Vec<Vec<Polynomial>> = Vec::new();
    meter.growth(&mut levels, dimensions)?;
    levels.resize_with(dimensions, Vec::new);
    let mut time = Vec::new();
    for coordinate in (1..=dimensions).rev() {
        let mut unique = Vec::new();
        for p in set {
            keep(&mut unique, p, meter)?;
        }
        levels[coordinate - 1] = copy_row(&unique, meter)?;
        let mut projected = Vec::new();
        let mut reducta = Vec::new();
        for p in &unique {
            meter.poll()?;
            let mut reductum = p.copy(meter)?;
            for degree in (0..=p.degree_checked(coordinate, meter)?.unwrap_or(0)).rev() {
                let coefficient = p.coefficient(coordinate, degree, meter)?;
                // Retain the signed time coefficients read by elimination,
                // including constant decisions. Canonical scaling below is
                // only for projection deduplication, not their provenance.
                if coordinate == 1 {
                    let decision = coefficient.univariate(meter)?;
                    if !contains_checked(&time, &decision, meter)? {
                        meter.growth(&mut time, 1)?;
                        time.push(decision);
                    }
                }
                keep(&mut projected, coefficient, meter)?;
                if degree > 0 && reductum.degree_checked(coordinate, meter)? == Some(degree) {
                    keep(&mut reducta, reductum.copy(meter)?, meter)?;
                }
                reductum = reductum.without_degree(coordinate, degree, meter)?;
            }
        }
        for h in &reducta {
            let derivative = h.derivative(coordinate, meter)?;
            for order in 0..derivative.degree_checked(coordinate, meter)?.unwrap_or(0) {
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
                    .degree_checked(coordinate, meter)?
                    .unwrap_or(0)
                    .min(g.degree_checked(coordinate, meter)?.unwrap_or(0))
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
        if !contains_checked(&time, &decision, meter)? {
            meter.growth(&mut time, 1)?;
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
        crate::hybrid_replay::check::q(i)
    }
    fn c(i: i64) -> Polynomial {
        Polynomial::constant(n(i))
    }

    fn square(p: &Polynomial, meter: &HybridCheck<'_>) -> Polynomial {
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
        let meter_bounds = crate::hybrid_replay::HybridReplayBounds::unlimited();
        let mut meter = HybridCheck::replay(&meter_bounds);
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
        kernel.prefix.push(Coordinate::Root(
            roots[1].copy(kernel.meter).expect("copy root under bounds"),
        ));
        assert_eq!(kernel.sign(&x).unwrap(), Ordering::Greater);
        assert!(
            kernel.roots(&fiber, 2).unwrap().is_empty(),
            "identically zero fiber has no isolated roots"
        );
        let roots = kernel.roots(&lowered, 2).unwrap();
        assert_eq!(roots.len(), 1, "specialized fiber is y+1");
        kernel.prefix.push(Coordinate::Root(
            roots[0].copy(kernel.meter).expect("copy root under bounds"),
        ));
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
        let meter_bounds = crate::hybrid_replay::HybridReplayBounds::unlimited();
        let mut meter = HybridCheck::replay(&meter_bounds);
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
        kernel.prefix.push(Coordinate::Root(
            roots[1].copy(kernel.meter).expect("copy root under bounds"),
        ));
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
        let meter_bounds = crate::hybrid_replay::HybridReplayBounds::unlimited();
        let mut meter = HybridCheck::replay(&meter_bounds);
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
            time.iter().any(|p| p.degree().unwrap_or(0) > 0
                && p.eval(&n(0), &meter).expect("unlimited algebra").is_zero()),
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
        let meter_bounds = crate::hybrid_replay::HybridReplayBounds::unlimited();
        let mut meter = HybridCheck::replay(&meter_bounds);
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
                base.copy(&meter).expect("copy polynomial under bounds")
            };
            for negative in [false, true] {
                let p = if negative {
                    p.neg(&mut meter).unwrap()
                } else {
                    p.copy(&meter).expect("copy polynomial under bounds")
                };
                let mut kernel = Kernel::new(&time, &mut meter);
                assert_eq!(
                    kernel.count(&p, 1, &Bound::Below, &Bound::Above).unwrap(),
                    3
                );
                for (low, high, expected) in [(-3, -1, 0), (0, 2, -1), (2, 4, 1)] {
                    let low = n(low);
                    let high = n(high);
                    assert_eq!(
                        kernel
                            .tarski(&p, &q, 1, &Bound::At(&low), &Bound::At(&high))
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
            let time = ExactReal::Rational(crate::hybrid_replay::check::q(0));
            let meter_bounds = crate::hybrid_replay::HybridReplayBounds::unlimited();
            let mut meter = HybridCheck::replay(&meter_bounds);
            let mut kernel = Kernel::new(&time, &mut meter);
            let one = crate::hybrid_replay::check::q(1);
            kernel.prefix = (0..DEPTH)
                .map(|_| {
                    Coordinate::Rational(
                        kernel
                            .meter
                            .copy(&one)
                            .expect("copy coordinate under bounds"),
                    )
                })
                .collect();
            // The top coordinate itself, `x_DEPTH`, at 1.
            let mut powers = vec![0; DEPTH + 1];
            powers[DEPTH] = 1;
            let top = Polynomial(BTreeMap::from([(powers, one)]));
            assert_eq!(
                kernel.sign_over(&top, DEPTH).expect("a sign"),
                Ordering::Greater
            );
            kernel.prefix.clear();
            let levels: Vec<Vec<Polynomial>> = (0..DEPTH).map(|_| Vec::new()).collect();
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
            let meter_bounds = crate::hybrid_replay::HybridReplayBounds::unlimited();
            let mut meter = HybridCheck::replay(&meter_bounds);
            let size = 400;
            let two = Polynomial::constant(crate::hybrid_replay::check::q(2));
            let rows: Vec<Vec<Polynomial>> = (0..size)
                .map(|row| {
                    (0..size)
                        .map(|column| {
                            if row == column {
                                two.copy(&meter).expect("copy polynomial under bounds")
                            } else {
                                Polynomial::constant(zero())
                            }
                        })
                        .collect()
                })
                .collect();
            let value = determinant(&rows, &mut meter).expect("a determinant");
            assert_eq!(value.constant_sign(), Some(Ordering::Greater));
            let small: Vec<Vec<Polynomial>> = rows[..3]
                .iter()
                .map(|row| {
                    row[..3]
                        .iter()
                        .map(|polynomial| {
                            polynomial
                                .copy(&meter)
                                .expect("copy polynomial under bounds")
                        })
                        .collect()
                })
                .collect();
            let eight = determinant(&small, &mut meter).expect("a determinant");
            assert_eq!(
                eight,
                Polynomial::constant(crate::hybrid_replay::check::q(8))
            );
        });
    }
}
