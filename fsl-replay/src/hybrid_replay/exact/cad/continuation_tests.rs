// SPDX-License-Identifier: AGPL-3.0-or-later
//! Private sign/PRS work-boundary contribution to FR-450-AC-20.
//! These tests do not qualify the full public hybrid checker at arbitrary depth.

use super::*;
use ix_trace_rs::trace;

struct Recursive<'p, 'm> {
    time: &'p ExactReal,
    prefix: &'p [Coordinate],
    meter: &'m mut HybridReplayMeter,
}

impl Recursive<'_, '_> {
    fn sign_over(&mut self, p: &Polynomial, depth: usize) -> Result<Ordering> {
        let mut depth = depth;
        let mut p = std::borrow::Cow::Borrowed(p);
        loop {
            self.meter.charge_by(p.size())?;
            if p.0.is_empty() {
                return Ok(Ordering::Equal);
            }
            if depth == 0 {
                let p = p.univariate(self.meter)?;
                return self.time.sign_with(&p, &mut |w| self.meter.charge_by(w));
            }
            if p.degree(depth) == Some(0) {
                depth -= 1;
                continue;
            }
            match self.prefix[depth - 1].clone() {
                Coordinate::Rational(q) => {
                    let next = p.at(depth, &q, self.meter)?;
                    p = std::borrow::Cow::Owned(next);
                    depth -= 1;
                }
                Coordinate::Root(root) => {
                    let value = self.tarski(
                        &root.polynomial,
                        &p,
                        depth,
                        &Bound::At(root.low),
                        &Bound::At(root.high),
                    )?;
                    return Ok(value.cmp(&0));
                }
            }
        }
    }

    /// Specialization can lower the degree at every remainder, and can
    /// nullify an entire fiber. Drop those coefficients before all degree,
    /// parity, leading-sign and infinity decisions.
    fn trimmed(&mut self, p: &Polynomial, coordinate: usize) -> Result<Polynomial> {
        let mut p = p.clone();
        while let Some(degree) = p.degree(coordinate) {
            self.meter.charge_by(p.size())?;
            if self.sign_over(&p.coefficient(coordinate, degree), coordinate - 1)?
                != Ordering::Equal
            {
                break;
            }
            p.0.retain(|powers, _| powers.get(coordinate).copied().unwrap_or(0) != degree);
        }
        p.primitive(self.meter)
    }

    fn sign_at(&mut self, p: &Polynomial, coordinate: usize, bound: &Bound) -> Result<Ordering> {
        match bound {
            Bound::At(q) => {
                let p = p.at(coordinate, q, self.meter)?;
                self.sign_over(&p, coordinate - 1)
            }
            Bound::Below | Bound::Above => {
                let Some(degree) = p.degree(coordinate) else {
                    return Ok(Ordering::Equal);
                };
                let lead = self.sign_over(&p.coefficient(coordinate, degree), coordinate - 1)?;
                Ok(if matches!(bound, Bound::Below) && degree % 2 == 1 {
                    lead.reverse()
                } else {
                    lead
                })
            }
        }
    }

    /// Positive multiple of the negative Euclidean remainder. Each actual
    /// cancellation multiplies by the specialized divisor lead; correct
    /// its sign using the ACTUAL number of steps, including degree drops.
    fn negated_remainder(
        &mut self,
        a: &Polynomial,
        b: &Polynomial,
        coordinate: usize,
    ) -> Result<Polynomial> {
        let mut remainder = self.trimmed(a, coordinate)?;
        let degree = b.degree(coordinate).expect("a PRS divisor is nonzero");
        let lead = b.coefficient(coordinate, degree);
        let negative = self.sign_over(&lead, coordinate - 1)? == Ordering::Less;
        let mut odd = false;
        while let Some(top) = remainder.degree(coordinate).filter(|top| *top >= degree) {
            self.meter
                .charge_by(remainder.size().saturating_mul(b.size()))?;
            let factor = remainder.coefficient(coordinate, top);
            let subtrahend = b
                .shifted(coordinate, top - degree, self.meter)?
                .mul(&factor, self.meter)?;
            remainder = remainder
                .mul(&lead, self.meter)?
                .sub(&subtrahend, self.meter)?;
            remainder = self.trimmed(&remainder, coordinate)?;
            odd = !odd;
        }
        if negative && odd {
            Ok(remainder)
        } else {
            remainder.neg(self.meter)
        }
    }

    fn tarski(
        &mut self,
        p: &Polynomial,
        q: &Polynomial,
        coordinate: usize,
        low: &Bound,
        high: &Bound,
    ) -> Result<i64> {
        self.meter.charge_by(p.size().saturating_mul(q.size()))?;
        let p = self.trimmed(p, coordinate)?;
        let second = p.derivative(coordinate, self.meter)?.mul(q, self.meter)?;
        let second = self.trimmed(&second, coordinate)?;
        let mut sequence = vec![p];
        if !second.0.is_empty() {
            sequence.push(second);
        }
        while sequence.len() > 1 {
            let len = sequence.len();
            let next =
                self.negated_remainder(&sequence[len - 2], &sequence[len - 1], coordinate)?;
            if next.0.is_empty() {
                break;
            }
            sequence.push(next);
        }
        let mut variation = |bound: &Bound| -> Result<i64> {
            let mut previous = Ordering::Equal;
            let mut changes = 0_i64;
            for p in &sequence {
                let sign = self.sign_at(p, coordinate, bound)?;
                if sign != Ordering::Equal {
                    if previous != Ordering::Equal && previous != sign {
                        changes += 1;
                    }
                    previous = sign;
                }
            }
            Ok(changes)
        };
        Ok(variation(low)? - variation(high)?)
    }
}

#[derive(Clone, Copy, Debug)]
enum Operation {
    Sign,
    Trim,
    AtLow,
    AtHigh,
    Below,
    Above,
    Remainder,
    TarskiFinite,
    TarskiInfinite,
}

#[derive(Debug, Eq, PartialEq)]
enum Answer {
    Sign(Ordering),
    Polynomial(Polynomial),
    Query(i64),
}

fn n(value: i64) -> Rational {
    Rational::from_integer(value.into())
}

fn c(value: i64) -> Polynomial {
    Polynomial::constant(n(value))
}

fn root_polynomial(coordinate: usize) -> Polynomial {
    let mut powers = vec![0; coordinate + 1];
    powers[coordinate] = 2;
    Polynomial(BTreeMap::from([(Vec::new(), n(-2)), (powers, n(1))]))
}

fn root_prefix(depth: usize) -> Vec<Coordinate> {
    (1..=depth)
        .map(|coordinate| {
            Coordinate::Root(Root {
                polynomial: root_polynomial(coordinate),
                low: n(1),
                high: n(2),
            })
        })
        .collect()
}

/// Every root is the unique positive zero of x_i^2-2 in (1,2);
/// the defining polynomials are independent of every earlier sample.
fn zero_query(depth: usize) -> Polynomial {
    Polynomial(BTreeMap::from([(vec![1; depth + 1], n(1))]))
}

/// x_D + t*x_1*...*x_(D-1); the time-zero sign is positive.
/// Its PRS remainder's leading coefficient forces the deep zero-query chain.
fn positive_query(depth: usize) -> Polynomial {
    let mut top = vec![0; depth + 1];
    top[depth] = 1;
    Polynomial(BTreeMap::from([(top, n(1)), (vec![1; depth], n(1))]))
}

fn actual(
    operation: Operation,
    kernel: &mut Kernel<'_>,
    p: &Polynomial,
    q: &Polynomial,
    depth: usize,
) -> Result<Answer> {
    match operation {
        Operation::Sign => kernel.sign_over(q, depth).map(Answer::Sign),
        Operation::Trim => kernel.trimmed(q, depth).map(Answer::Polynomial),
        Operation::AtLow => kernel.sign_at(q, depth, &Bound::At(n(1))).map(Answer::Sign),
        Operation::AtHigh => kernel.sign_at(q, depth, &Bound::At(n(2))).map(Answer::Sign),
        Operation::Below => kernel.sign_at(q, depth, &Bound::Below).map(Answer::Sign),
        Operation::Above => kernel.sign_at(q, depth, &Bound::Above).map(Answer::Sign),
        Operation::Remainder => kernel
            .negated_remainder(p, &Polynomial::variable(depth), depth)
            .map(Answer::Polynomial),
        Operation::TarskiFinite => kernel
            .tarski(p, q, depth, &Bound::At(n(1)), &Bound::At(n(2)))
            .map(Answer::Query),
        Operation::TarskiInfinite => kernel
            .tarski(p, q, depth, &Bound::Below, &Bound::Above)
            .map(Answer::Query),
    }
}

fn prior(
    operation: Operation,
    kernel: &mut Recursive<'_, '_>,
    p: &Polynomial,
    q: &Polynomial,
    depth: usize,
) -> Result<Answer> {
    match operation {
        Operation::Sign => kernel.sign_over(q, depth).map(Answer::Sign),
        Operation::Trim => kernel.trimmed(q, depth).map(Answer::Polynomial),
        Operation::AtLow => kernel.sign_at(q, depth, &Bound::At(n(1))).map(Answer::Sign),
        Operation::AtHigh => kernel.sign_at(q, depth, &Bound::At(n(2))).map(Answer::Sign),
        Operation::Below => kernel.sign_at(q, depth, &Bound::Below).map(Answer::Sign),
        Operation::Above => kernel.sign_at(q, depth, &Bound::Above).map(Answer::Sign),
        Operation::Remainder => kernel
            .negated_remainder(p, &Polynomial::variable(depth), depth)
            .map(Answer::Polynomial),
        Operation::TarskiFinite => kernel
            .tarski(p, q, depth, &Bound::At(n(1)), &Bound::At(n(2)))
            .map(Answer::Query),
        Operation::TarskiInfinite => kernel
            .tarski(p, q, depth, &Bound::Below, &Bound::Above)
            .map(Answer::Query),
    }
}

fn compare(
    operation: Operation,
    prefix: &[Coordinate],
    p: &Polynomial,
    q: &Polynomial,
    budget: u64,
) -> u64 {
    let time = ExactReal::Rational(n(0));
    let mut old_meter = HybridReplayMeter::new(budget);
    let expected = prior(
        operation,
        &mut Recursive {
            time: &time,
            prefix,
            meter: &mut old_meter,
        },
        p,
        q,
        prefix.len(),
    );
    if budget == u64::MAX {
        assert!(
            expected.is_ok(),
            "the valid bounded prior operation must complete: {expected:?}"
        );
    }
    let mut new_meter = HybridReplayMeter::new(budget);
    let found = actual(
        operation,
        &mut Kernel {
            time: &time,
            prefix: prefix.to_vec(),
            meter: &mut new_meter,
        },
        p,
        q,
        prefix.len(),
    );
    assert_eq!(found, expected, "{operation:?}, budget={budget}");
    assert_eq!(
        new_meter.consumed(),
        old_meter.consumed(),
        "{operation:?}, budget={budget}"
    );
    new_meter.consumed()
}

/// The existing recursive bodies are the oracle at bounded dimensions.
/// Actual sign/PRS results, successful work and denial work all agree.
/// The public Coupled lasso/settlement obligations have their separate tests.
#[trace("FR-450-AC-20")]
#[test]
fn cad_continuations_preserve_prior_sign_prs_and_work_boundaries() {
    let operations = [
        Operation::Sign,
        Operation::Trim,
        Operation::AtLow,
        Operation::AtHigh,
        Operation::Below,
        Operation::Above,
        Operation::Remainder,
        Operation::TarskiFinite,
        Operation::TarskiInfinite,
    ];
    for depth in 1..=3 {
        for rational_stride in [0, 1, 2] {
            let mut prefix = root_prefix(depth);
            if rational_stride != 0 {
                for (index, coordinate) in prefix.iter_mut().enumerate() {
                    if index % rational_stride == 0 {
                        *coordinate = Coordinate::Rational(n(1));
                    }
                }
            }
            let base = root_polynomial(depth);
            let time = ExactReal::Rational(n(0));
            let mut fixture_meter = HybridReplayMeter::new(u64::MAX);
            assert_eq!(
                Kernel {
                    time: &time,
                    prefix: prefix.clone(),
                    meter: &mut fixture_meter,
                }
                .count(&base, depth, &Bound::At(n(1)), &Bound::At(n(2))),
                Ok(1),
                "the fixture interval isolates exactly one defining root"
            );
            let negative = base.neg(&mut HybridReplayMeter::new(u64::MAX)).unwrap();
            let queries = [
                c(1),
                c(-1),
                zero_query(depth),
                positive_query(depth),
                base.clone(),
            ];
            for p in [&base, &negative] {
                for q in &queries {
                    for operation in operations {
                        let work = compare(operation, &prefix, p, q, u64::MAX);
                        assert!(work > 0);
                        compare(operation, &prefix, p, q, work);
                        compare(operation, &prefix, p, q, work - 1);
                        compare(operation, &prefix, p, q, 0);
                        // Exhaust every admission cut point for small cases;
                        // larger cases retain early/middle/final denials.
                        if work <= 64 {
                            for budget in 1..work {
                                compare(operation, &prefix, p, q, budget);
                            }
                        } else {
                            compare(operation, &prefix, p, q, 1);
                            compare(operation, &prefix, p, q, work / 2);
                        }
                    }
                }
            }
        }
    }
}

fn measured_sign(
    prefix: &mut Vec<Coordinate>,
    query: &Polynomial,
    budget: u64,
) -> (Result<Ordering>, u64) {
    let time = ExactReal::Rational(n(0));
    let mut meter = HybridReplayMeter::new(budget);
    let mut kernel = Kernel {
        time: &time,
        prefix: std::mem::take(prefix),
        meter: &mut meter,
    };
    let found = kernel.sign(query);
    *prefix = std::mem::take(&mut kernel.prefix);
    (found, meter.consumed())
}

/// This private work-boundary fixture actually traverses nonrational Roots.
/// Dense exponent vectors already cost D*(D+3)/2 usize words in the prefix:
/// D=100,000 alone costs about 40 GB on 64-bit before maps or continuations.
/// Its lower depth needs a separately recorded scoped-parent 512 KiB failure;
/// this test does not claim the public hybrid checker qualification of AC-5.
#[trace("FR-450-AC-20")]
#[test]
fn cad_algebraic_root_work_boundaries_complete_on_a_small_stack() {
    const DEPTH: usize = 1024;
    super::super::super::deep::on_small_stack(|| {
        let mut prefix = root_prefix(DEPTH);
        let positive = positive_query(DEPTH);
        // Positive query first: its pseudo-remainder, not merely the
        // leading-term trim, descends through the remaining Root prefix.
        let (result, work) = measured_sign(&mut prefix, &positive, u64::MAX);
        assert_eq!(result, Ok(Ordering::Greater));
        assert!(work > 0);
        assert_eq!(
            measured_sign(&mut prefix, &positive, u64::MAX),
            (Ok(Ordering::Greater), work)
        );
        assert_eq!(
            measured_sign(&mut prefix, &positive, work),
            (Ok(Ordering::Greater), work)
        );
        let (denied, consumed) = measured_sign(&mut prefix, &positive, work - 1);
        assert_eq!(
            denied,
            Err(HybridReplayRefusal::ResourceExhausted {
                counter: filament_exact::LimitKind::WorkUnits,
            })
        );
        assert!(consumed <= work - 1);
        let (zero, _) = measured_sign(&mut prefix, &zero_query(DEPTH), u64::MAX);
        assert_eq!(zero, Ok(Ordering::Equal));
        assert_eq!(prefix.len(), DEPTH);
        // Prefix, both polynomial queries and engine temporaries release
        // normally on this same small stack.
    });
}
