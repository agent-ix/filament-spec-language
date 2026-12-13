// SPDX-License-Identifier: AGPL-3.0-or-later
use super::*;
use ix_trace_rs::implements;
/// The quotient is monotone in each operand while the divisor keeps one sign,
/// so its extremes are found by running the kernel, with an unlimited meter,
/// at the dividend's ends against the ends of each sign's part of the divisor
/// interval. A divisor of 0 yields no value. The remainder is not monotone
/// (`a mod 5` is 0 at both ends of `[0, 10]` and 4 in between), so its
/// interval comes from the largest divisor magnitude and the law.
#[implements("FR-562-AC-3", "FR-562-AC-8")]
pub(super) fn division_interval(
    operator: IntegerDivisionOperator,
    selection: Option<AdmittedIntegerDivision>,
    (al, ah): (i128, i128),
    (bl, bh): (i128, i128),
) -> Option<(i128, i128)> {
    let remainder_law = match operator {
        IntegerDivisionOperator::Mod => Some(DivisionProfile::Euclidean),
        IntegerDivisionOperator::Rem => Some(selection?.profile()),
        IntegerDivisionOperator::Div => None,
    };
    if let Some(law) = remainder_law {
        let bound = bl
            .saturating_abs()
            .max(bh.saturating_abs())
            .saturating_sub(1)
            .max(0);
        return Some(match law {
            DivisionProfile::Euclidean => (0, bound),
            DivisionProfile::Floor if bl > 0 => (0, bound),
            DivisionProfile::Floor if bh < 0 => (-bound, 0),
            DivisionProfile::Truncating if al >= 0 => (0, bound),
            DivisionProfile::Truncating if ah <= 0 => (-bound, 0),
            DivisionProfile::Floor | DivisionProfile::Truncating => (-bound, bound),
        });
    }
    let mut meter = Meter::new(ScalarLimits {
        integer_bits: u64::MAX,
        decimal_digits: u64::MAX,
        scale_expansion: u64::MAX,
        text_input_bytes: u64::MAX,
        text_scalars: u64::MAX,
        normalized_scalars: u64::MAX,
        unit_edges: u64::MAX,
        value_occurrences: u64::MAX,
        work_units: u64::MAX,
        result_units: u64::MAX,
        projection_bytes: u64::MAX,
    });
    // The ends of the negative and of the positive part of the divisor.
    let divisors = [bl, bh, -1, 1]
        .into_iter()
        .filter(|divisor| *divisor != 0 && (bl..=bh).contains(divisor));
    let mut interval: Option<(i128, i128)> = None;
    for divisor in divisors {
        for dividend in [al, ah] {
            let result = divide(
                operator,
                selection.as_ref(),
                &Integer::from(dividend),
                &Integer::from(divisor),
                &mut meter,
            )?;
            let Outcome::Completed(result) = result else {
                return None;
            };
            let value = i128::from(integer_to_i64(&result)?);
            interval = Some(interval.map_or((value, value), |(low, high)| {
                (low.min(value), high.max(value))
            }));
        }
    }
    // A divisor that is only ever 0 yields no value, so any interval is sound.
    Some(interval.unwrap_or((0, 0)))
}

/// The kernel call the interpreter makes for `operator` (S6a,
/// `IntegerDivision`), or `None` when `div` or `rem` has no admitted
/// selection.
#[implements("FR-562-AC-2", "FR-562-AC-3", "FR-562-AC-4")]
pub(crate) fn divide(
    operator: IntegerDivisionOperator,
    selection: Option<&AdmittedIntegerDivision>,
    dividend: &Integer,
    divisor: &Integer,
    meter: &mut Meter,
) -> Option<Outcome<Integer>> {
    let member = match operator {
        IntegerDivisionOperator::Mod => {
            return Some(filament_eval::modulo(
                dividend,
                divisor,
                &IntegerDomain::Mathematical,
                meter,
            ))
        }
        IntegerDivisionOperator::Div => DivisionMember::Quotient,
        IntegerDivisionOperator::Rem => DivisionMember::Remainder,
    };
    Some(fsl_semantics::value::divide(
        selection?,
        member,
        dividend,
        divisor,
        &IntegerDomain::Mathematical,
        meter,
    ))
}

#[cfg(test)]
mod tests {
    use super::*;

    /// A remainder with no admitted division selection has no interval, so the
    /// entry is listed unsupported at prepare instead of faulting at run time
    /// (`jit-division-selection-missing`); `mod` needs none.
    #[test]
    fn a_remainder_without_a_selection_has_no_interval() {
        assert_eq!(
            division_interval(IntegerDivisionOperator::Rem, None, (0, 10), (1, 5)),
            None
        );
        assert_eq!(
            division_interval(IntegerDivisionOperator::Mod, None, (0, 10), (1, 5)),
            Some((0, 4))
        );
    }
}
