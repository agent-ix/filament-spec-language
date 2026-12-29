// SPDX-License-Identifier: AGPL-3.0-or-later
//! EN-5 stationary survival from a checked, closed source layer.

use super::*;
use crate::exact_probabilistic::{
    build_stationary_recurrence, BudgetedProductError, ProbEdge, ProbStateId, StationaryBuild, Q,
};
use filament_exact::{Integer, IntegerArithmetic};

pub(super) fn unsupported(claim: fsl_replay::ClaimRef<'_>) -> EngineReport {
    unsupported_graph_failure(
        &ExactProbabilityGraphError::UnsupportedClaimForm,
        Some(claim),
    )
    .unwrap_or_else(|| not_yet(NOT_YET))
}

fn horizon(claim: fsl_replay::ClaimRef<'_>) -> Option<u64> {
    match &claim.form() {
        ProbForm::Probability {
            event: Event::Formula { horizon, .. },
            ..
        } => Some(*horizon),
        _ => None,
    }
}

// The two ordered actions must have equal shares and identical full
// distributions. Never admit an action on the basis of its name alone.
fn transfer(
    edges: &[ProbEdge],
    fault: ProbStateId,
    exec: &ItemExec<'_>,
) -> Result<Option<Q>, Fail> {
    let [a, b, c, d] = edges else {
        return Ok(None);
    };
    // Canonical transition order need not keep all draws for one action
    // adjacent. Pair a second draw of the same identity, keeping the source
    // array untouched for evidence and any subsequent diagnostic.
    let (b, c, d) = if a.action == b.action {
        (b, c, d)
    } else if a.action == c.action {
        (c, b, d)
    } else {
        (d, b, c)
    };
    let (Some(first), Some(second)) = (&a.action, &c.action) else {
        return Ok(None);
    };
    if first == second || a.action != b.action || c.action != d.action {
        return Ok(None);
    }
    let mut healthy = None;
    let mut failed = None;
    let (c, d) = if a.to == c.to { (c, d) } else { (d, c) };
    for (left, right) in [(a, c), (b, d)] {
        let (Some(left_draw), Some(right_draw)) = (&left.draw, &right.draw) else {
            return Ok(None);
        };
        if left.to != right.to
            || !fsl_eval::simulation::model::same_values(left_draw, right_draw)
            || left.probability != right.probability
            || left.probability.numerator().is_negative()
            || left.probability.denominator().magnitude_bits() > 64
        {
            return Ok(None);
        }
        let dest = if left.to == fault {
            &mut failed
        } else {
            &mut healthy
        };
        if dest.replace(&left.probability).is_some() {
            return Ok(None);
        }
    }
    let (Some(survive), Some(fail)) = (healthy, failed) else {
        return Ok(None);
    };
    if exec.add(survive, fail)? != exec.small(1, 2)? {
        return Ok(None);
    }
    let base = exec.add(survive, survive)?;
    // The studied normalization and cross-cancellation template is specific
    // to this source-derived pair. Other rational powers remain unqualified.
    Ok((base == exec.small(9_999_999, 10_000_000)?).then_some(base))
}

fn multiply(exec: &ItemExec<'_>, a: &Integer, b: &Integer) -> Result<Integer, Fail> {
    exec.integer_arithmetic(IntegerArithmetic::Multiply(a, b))
}

// Base is already reduced. Square each component and, for a set bit,
// multiply it by the corresponding base component. Normalize only once.
fn power(base: &Rational, n: u64, exec: &ItemExec<'_>) -> Result<Q, Fail> {
    exec.poll().map_err(Fail::Stopped)?;
    if n == 0 {
        return exec.one();
    }
    let mut numerator = exec.copy_integer(base.numerator())?;
    let mut denominator = exec.copy_integer(base.denominator())?;
    for bit in (0..n.ilog2()).rev() {
        numerator = multiply(exec, &numerator, &numerator)?;
        denominator = multiply(exec, &denominator, &denominator)?;
        if n & (1_u64 << bit) != 0 {
            numerator = multiply(exec, &numerator, base.numerator())?;
            denominator = multiply(exec, &denominator, base.denominator())?;
        }
    }
    exec.ratio(&numerator, &denominator)
}

#[implements("FR-741-AC-12", "FR-741-AC-18")]
pub(super) fn build<'a>(
    cx: &ProductCx<'a>,
    request: ProductRequest<'a>,
    candidate: Option<&mut candidate::CandidateBudget<'_, '_>>,
    exec: &'a ItemExec<'a>,
    accounting: &mut accounting::Capture,
) -> Step<StationaryBuild> {
    let Some(candidate) = candidate else {
        return stop(unsupported(cx.claim));
    };
    let request = accounting::product(accounting, request);
    match build_stationary_recurrence(
        request,
        candidate.identity,
        exec,
        cx.cancel,
        candidate::NativeProbabilityOperations,
    ) {
        Ok(other) => Ok(other),
        Err(BudgetedProductError::Product(error)) => stop(build_refusal(error, cx.subject(), exec)),
        Err(BudgetedProductError::Key(error)) => stop(document_failure_at_claim(
            candidate::key_refusal(&exec.ctx(), *error),
            cx.subject(),
            cx.claim,
            exec,
        )),
    }
}

#[implements("FR-741-AC-12", "FR-741-AC-18")]
pub(super) fn run<'a>(
    cx: &ProductCx<'a>,
    layer: StationaryBuild,
    exec: &'a ItemExec<'a>,
    accounting: &mut accounting::Capture,
    construction: Option<super::super::AnalyzePhaseInterval<'_>>,
    through_answer: Option<super::super::AnalyzePhaseInterval<'_>>,
) -> EngineReport {
    let Some(n) = horizon(cx.claim) else {
        return unsupported(cx.claim);
    };
    let failure = |error| document_failure_at_claim(error, cx.subject(), cx.claim, exec);
    let (edges, fault, initially_false) = match layer {
        StationaryBuild::Layer {
            edges,
            fault,
            initially_false,
        } => (edges, fault, initially_false),
        StationaryBuild::StateLimit => return max_states_limit(&cx.limits, cx.subject(), exec),
        StationaryBuild::Undefined(path, monitor) => {
            return undefined::run(
                cx.simulation.clone(),
                cx.claim,
                path,
                monitor,
                &cx.limits,
                cx.cancel,
                cx.subject(),
                cx.tamper_witness,
                exec,
                accounting,
            );
        }
        StationaryBuild::Unsupported => return unsupported(cx.claim),
    };
    let base = match fault {
        Some(id) if n > 0 => match transfer(&edges, id, exec) {
            Ok(Some(base)) => base,
            Ok(None) => return unsupported(cx.claim),
            Err(error) => return failure(candidate::arithmetic_error(error)),
        },
        None if n == 0 || initially_false => match exec.one() {
            Ok(one) => one,
            Err(error) => return failure(candidate::arithmetic_error(error)),
        },
        _ => return unsupported(cx.claim),
    };
    drop(construction);
    let solving = super::super::AnalyzePhase::ExactRationalSolve.begin(cx.phases);
    let max_bits = accounting::rational_bits(accounting, cx.limits.max_rational_bits);
    let minimum_bits = base
        .denominator()
        .magnitude_bits()
        .saturating_sub(1)
        .saturating_mul(n)
        .saturating_add(1);
    if !initially_false && minimum_bits > max_bits {
        return rational_bits_limit(&cx.limits, cx.subject(), exec);
    }
    let solved = if initially_false {
        exec.zero()
    } else {
        power(&base, n, exec)
    };
    let value = match solved {
        Ok(value) => value,
        Err(error) => return failure(candidate::arithmetic_error(error)),
    };
    if value.max_part_bits() > max_bits {
        return rational_bits_limit(&cx.limits, cx.subject(), exec);
    }
    drop(solving);
    let ProbForm::Probability { bound, .. } = &cx.claim.form() else {
        return unsupported(cx.claim);
    };
    let satisfies = match bound {
        Bound::AtLeast(bound) => exec.ge(&value, bound),
        Bound::AtMost(bound) => exec.le(&value, bound),
    };
    let holds = match satisfies {
        Ok(holds) => holds,
        Err(error) => return failure(candidate::arithmetic_error(error)),
    };
    drop(through_answer);
    computed_probability(&value, holds, cx)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::exact_probabilistic::{ExactProbLimits, ItemBounds};
    use ix_trace_rs::trace;

    #[test]
    #[trace("FR-741-AC-19")]
    fn stationary_power_matches_exact_components_across_the_ladder() {
        let bounds = ItemBounds::new(&ExactProbLimits::default(), &Cancel::new());
        let item = bounds.exec();
        let base = item.small(9_999_999, 10_000_000).expect("base");
        for n in [0_u64, 1, 10, 100, 300, 1000] {
            let expected = base
                .pow(&Integer::from(n), item.bounds(), item.storage())
                .expect("reference power");
            assert_eq!(*power(&base, n, &item).expect("stationary power"), expected);
        }
    }

    #[test]
    #[trace("FR-203-AC-41")]
    fn stationary_power_respects_the_item_cancellation() {
        let cancel = Cancel::new();
        let bounds = ItemBounds::new(&ExactProbLimits::default(), &cancel);
        let item = bounds.exec();
        let base = item.small(9_999_999, 10_000_000).expect("base");
        cancel.cancel(filament_exact::CancelCause::Requested);
        assert!(matches!(power(&base, 1000, &item), Err(Fail::Stopped(_))));
    }
}
