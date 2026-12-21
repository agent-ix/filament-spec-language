// SPDX-License-Identifier: AGPL-3.0-or-later
use super::*;
use filament_exact::{evaluate_native_integer_division, NativeInteger};
use fsl_eval::context::EvalContext;
use ix_trace_rs::implements;
/// The quotient is monotone in each operand while the divisor keeps one sign,
/// so its extremes are found by running the kernel's native division, under
/// the fixed finite analysis bounds, at the dividend's ends against the ends
/// of each sign's part of the divisor interval. A divisor of 0 yields no
/// value. The remainder is not monotone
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
    // The ends of the negative and of the positive part of the divisor.
    let profile = selection.as_ref()?.profile();
    let context = analysis();
    let divisors = [bl, bh, -1, 1]
        .into_iter()
        .filter(|divisor| *divisor != 0 && (bl..=bh).contains(divisor));
    let mut interval: Option<(i128, i128)> = None;
    for divisor in divisors {
        for dividend in [al, ah] {
            let result = evaluate_native_integer_division(
                profile,
                DivisionMember::Quotient,
                NativeInteger::new(dividend),
                NativeInteger::new(divisor),
                None,
                context.bounds(),
                context.storage(),
            );
            let Outcome::Completed(result) = result else {
                return None;
            };
            let value = i128::from(context.to_i64(&result.to_integer())?);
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
    exec: &EvalContext<'_>,
) -> Option<Outcome<Integer>> {
    let member = match operator {
        IntegerDivisionOperator::Mod => {
            return Some(filament_exact::modulo(
                dividend,
                divisor,
                &IntegerDomain::Mathematical,
                exec.bounds(),
                exec.builder(),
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
        exec.bounds(),
        exec.builder(),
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
