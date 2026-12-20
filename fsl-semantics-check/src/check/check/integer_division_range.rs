// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-495: exact quotient corners and metered remainder quotient runs.

use filament_checked::node::IntegerDivisionOperator;
use filament_exact::{DivisionProfile, Integer, OrderingOperator, Stop};
use filament_semantic_value::location::ExpressionLocation;

use super::{refuse, CheckCause, SemanticCheckRefusal};
use crate::check::exact_ops::Exact;
use crate::check::ir::IntegerRange;

type Charge<'a> = &'a mut dyn FnMut() -> Result<(), SemanticCheckRefusal>;

/// The arithmetic of one derivation: its kernel operations and the location
/// a stop of one is refused at.
#[derive(Clone, Copy)]
struct Derivation<'a> {
    ops: Exact<'a>,
    at: &'a ExpressionLocation,
}

impl Derivation<'_> {
    fn stopped(self, stop: Stop) -> SemanticCheckRefusal {
        crate::check::stage_exec::stop_refusal(self.at, &stop)
    }

    fn quotient(
        self,
        a: &Integer,
        b: &Integer,
        law: DivisionProfile,
    ) -> Result<Integer, SemanticCheckRefusal> {
        if b.is_zero() {
            return Err(refuse(self.at, CheckCause::UnrepresentableBound));
        }
        self.ops
            .quotient(law, a, b)
            .map_err(|stop| self.stopped(stop))
    }

    fn hull(
        self,
        left: IntegerRange,
        right: IntegerRange,
    ) -> Result<IntegerRange, SemanticCheckRefusal> {
        Ok((
            self.ops
                .min_copy(&left.0, &right.0)
                .map_err(|stop| self.stopped(stop))?,
            self.ops
                .max_copy(&left.1, &right.1)
                .map_err(|stop| self.stopped(stop))?,
        ))
    }

    fn negated(self, (lo, hi): &IntegerRange) -> Result<IntegerRange, SemanticCheckRefusal> {
        Ok((
            self.ops.neg(hi).map_err(|stop| self.stopped(stop))?,
            self.ops.neg(lo).map_err(|stop| self.stopped(stop))?,
        ))
    }

    fn euclidean(
        self,
        (a, b): &IntegerRange,
        (lower, upper): &IntegerRange,
        charge: Charge<'_>,
    ) -> Result<IntegerRange, SemanticCheckRefusal> {
        super::modulo_interval::exact_interval(self.ops, a, b, lower, upper, charge).map_err(
            |error| match error {
                super::modulo_interval::ModuloRangeError::Refused(refusal) => refusal,
                super::modulo_interval::ModuloRangeError::Stopped(stop) => self.stopped(stop),
                super::modulo_interval::ModuloRangeError::Invariant(_) => refuse(
                    self.at,
                    CheckCause::InternalFault(Box::new(
                        crate::check::refusal::KeyFault::StageFault(
                            filament_semantic_value::catalog::InternalFault::new(
                                "check.integer-division",
                                "range-invariant",
                            ),
                        ),
                    )),
                ),
            },
        )
    }
}

/// Exact finite `div`/`rem` result interval, or no finite interval.
pub(super) fn infer(
    operator: IntegerDivisionOperator,
    law: DivisionProfile,
    dividend: Option<IntegerRange>,
    divisor: Option<IntegerRange>,
    ops: Exact<'_>,
    charge: Charge<'_>,
    at: &ExpressionLocation,
) -> Result<Option<IntegerRange>, SemanticCheckRefusal> {
    let derivation = Derivation { ops, at };
    let stopped = |stop| derivation.stopped(stop);
    let zero = Integer::zero();
    let one = Integer::one();
    if dividend
        .as_ref()
        .is_some_and(|(a, b)| a.is_zero() && b.is_zero())
        && operator == IntegerDivisionOperator::Rem
    {
        charge()?;
        return Ok(Some((Integer::zero(), zero)));
    }
    let Some((lo, hi)) = divisor else {
        charge()?;
        if operator == IntegerDivisionOperator::Div {
            if let Some((a, b)) = &dividend {
                let magnitude = ops
                    .max_copy(&ops.abs(a).map_err(stopped)?, &ops.abs(b).map_err(stopped)?)
                    .map_err(stopped)?;
                let cutoff = ops.add(&magnitude, &one).map_err(stopped)?;
                let negative = ops.neg(&cutoff).map_err(stopped)?;
                return infer(
                    operator,
                    law,
                    dividend,
                    Some((negative, cutoff)),
                    ops,
                    charge,
                    at,
                );
            }
        }
        return Ok(match (operator, law, dividend) {
            (IntegerDivisionOperator::Rem, DivisionProfile::Truncating, Some((a, b))) => Some((
                ops.min_copy(&a, &zero).map_err(stopped)?,
                ops.max_copy(&b, &zero).map_err(stopped)?,
            )),
            (IntegerDivisionOperator::Rem, DivisionProfile::Euclidean, Some((a, b)))
                if !a.is_negative() =>
            {
                Some((zero, b))
            }
            _ => None,
        });
    };
    let minus_one = ops.neg(&one).map_err(stopped)?;
    let mut signs = Vec::new();
    if lo.is_negative() {
        signs.push((
            ops.copy(&lo).map_err(stopped)?,
            ops.min_copy(&hi, &minus_one).map_err(stopped)?,
        ));
    }
    if ops
        .holds(&hi, OrderingOperator::Greater, &zero)
        .map_err(stopped)?
    {
        signs.push((
            ops.max_copy(&lo, &one).map_err(stopped)?,
            ops.copy(&hi).map_err(stopped)?,
        ));
    }
    if signs.is_empty() {
        return Ok(None);
    }
    let Some(dividend) = dividend else {
        if operator == IntegerDivisionOperator::Div {
            return Ok(None);
        }
        charge()?;
        let lo_abs = ops.abs(&lo).map_err(stopped)?;
        let hi_abs = ops.abs(&hi).map_err(stopped)?;
        let magnitude = ops
            .sub(&ops.max_copy(&lo_abs, &hi_abs).map_err(stopped)?, &one)
            .map_err(stopped)?;
        return Ok(Some(match law {
            DivisionProfile::Euclidean => (zero, magnitude),
            DivisionProfile::Truncating => (ops.neg(&magnitude).map_err(stopped)?, magnitude),
            DivisionProfile::Floor => (
                if lo.is_negative() {
                    ops.neg(&ops.sub(&lo_abs, &one).map_err(stopped)?)
                        .map_err(stopped)?
                } else {
                    Integer::zero()
                },
                if ops
                    .holds(&hi, OrderingOperator::Greater, &zero)
                    .map_err(stopped)?
                {
                    ops.sub(&hi, &one).map_err(stopped)?
                } else {
                    zero
                },
            ),
        }));
    };
    let mut result: Option<IntegerRange> = None;
    for (lo, hi) in signs {
        let found = match operator {
            IntegerDivisionOperator::Div => {
                charge()?;
                let mut minimum: Option<Integer> = None;
                let mut maximum: Option<Integer> = None;
                for a in [&dividend.0, &dividend.1] {
                    for b in [&lo, &hi] {
                        let value = derivation.quotient(a, b, law)?;
                        minimum = Some(match minimum {
                            Some(current) => ops.min_copy(&current, &value).map_err(stopped)?,
                            None => ops.copy(&value).map_err(stopped)?,
                        });
                        maximum = Some(match maximum {
                            Some(current) => ops.max_copy(&current, &value).map_err(stopped)?,
                            None => value,
                        });
                    }
                }
                let (Some(minimum), Some(maximum)) = (minimum, maximum) else {
                    return Err(refuse(at, CheckCause::UnrepresentableBound));
                };
                (minimum, maximum)
            }
            IntegerDivisionOperator::Rem => {
                let lo_abs = ops.abs(&lo).map_err(stopped)?;
                let hi_abs = ops.abs(&hi).map_err(stopped)?;
                let magnitudes = (
                    ops.min_copy(&lo_abs, &hi_abs).map_err(stopped)?,
                    ops.max_copy(&lo_abs, &hi_abs).map_err(stopped)?,
                );
                match law {
                    DivisionProfile::Euclidean => {
                        derivation.euclidean(&dividend, &magnitudes, charge)?
                    }
                    DivisionProfile::Floor if lo.is_negative() => {
                        derivation.negated(&derivation.euclidean(
                            &derivation.negated(&dividend)?,
                            &magnitudes,
                            charge,
                        )?)?
                    }
                    DivisionProfile::Floor => {
                        derivation.euclidean(&dividend, &magnitudes, charge)?
                    }
                    DivisionProfile::Truncating if dividend.1.is_negative() => {
                        derivation.negated(&derivation.euclidean(
                            &derivation.negated(&dividend)?,
                            &magnitudes,
                            charge,
                        )?)?
                    }
                    DivisionProfile::Truncating if !dividend.0.is_negative() => {
                        derivation.euclidean(&dividend, &magnitudes, charge)?
                    }
                    DivisionProfile::Truncating => {
                        let negative = derivation.negated(&derivation.euclidean(
                            &(Integer::zero(), ops.neg(&dividend.0).map_err(stopped)?),
                            &magnitudes,
                            charge,
                        )?)?;
                        let positive = derivation.euclidean(
                            &(Integer::zero(), ops.copy(&dividend.1).map_err(stopped)?),
                            &magnitudes,
                            charge,
                        )?;
                        derivation.hull(negative, positive)?
                    }
                }
            }
            IntegerDivisionOperator::Mod => return Ok(None),
        };
        result = Some(match result {
            Some(previous) => derivation.hull(previous, found)?,
            None => found,
        });
    }
    Ok(result)
}

#[cfg(all(test, not(feature = "test-heavy")))]
mod tests {
    use super::*;
    use crate::check::stage_exec::StageExec;
    use filament_exact::{DivisionMember, IntegerDomain, Outcome};
    use ix_trace_rs::trace;

    #[test]
    #[trace("TC-1284", "FR-495-AC-1")]
    fn finite_division_intervals_equal_the_hull_of_every_kernel_result() {
        let at =
            ExpressionLocation::root(filament_semantic_value::location::ExpressionOwner::Body {
                function: "range".to_owned(),
                index: 0,
            });
        let exec = StageExec::roomy();
        for law in DivisionProfile::ALL {
            let role = match law {
                DivisionProfile::Truncating => {
                    crate::value::definition::DefinitionRole::IntegerDivisionTruncating
                }
                DivisionProfile::Floor => {
                    crate::value::definition::DefinitionRole::IntegerDivisionFloor
                }
                DivisionProfile::Euclidean => {
                    crate::value::definition::DefinitionRole::IntegerDivisionEuclidean
                }
            };
            let selected = crate::check::admit_integer_division(&[role.reference()], None).unwrap();
            for a in -4_i64..=4 {
                for b in a..=4 {
                    for l in -3_i64..=3 {
                        for u in l..=3 {
                            if l == 0 && u == 0 {
                                continue;
                            }
                            for (operator, member) in [
                                (IntegerDivisionOperator::Div, DivisionMember::Quotient),
                                (IntegerDivisionOperator::Rem, DivisionMember::Remainder),
                            ] {
                                let found = infer(
                                    operator,
                                    law,
                                    Some((Integer::from(a), Integer::from(b))),
                                    Some((Integer::from(l), Integer::from(u))),
                                    Exact::new(exec.bounds(), exec.storage()),
                                    &mut || Ok(()),
                                    &at,
                                )
                                .unwrap()
                                .unwrap();
                                let mut values = Vec::new();
                                for x in a..=b {
                                    for y in l..=u {
                                        if y == 0 {
                                            continue;
                                        }
                                        let actual = crate::value::divide(
                                            &selected,
                                            member,
                                            &Integer::from(x),
                                            &Integer::from(y),
                                            &IntegerDomain::Mathematical,
                                            exec.bounds(),
                                            exec.storage(),
                                        );
                                        let Outcome::Completed(value) = actual else {
                                            panic!("{actual:?}")
                                        };
                                        values.push(value);
                                    }
                                }
                                assert_eq!(
                                    found,
                                    (
                                        values
                                            .iter()
                                            .min()
                                            .unwrap()
                                            .checked_copy(exec.bounds(), exec.storage())
                                            .unwrap(),
                                        values.into_iter().max().unwrap()
                                    ),
                                    "{law:?} {operator:?}: [{a},{b}] by [{l},{u}]"
                                );
                            }
                        }
                    }
                }
            }
        }
    }
}
