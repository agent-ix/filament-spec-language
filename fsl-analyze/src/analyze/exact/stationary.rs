// SPDX-License-Identifier: AGPL-3.0-or-later
//! Required EN-5 stationary survival candidate. A computed number alone
//! cannot settle an item: publication requires independent compact evidence.

use super::*;
use crate::exact_probabilistic::{
    build_stationary_recurrence, stationary_accounting, BudgetedProductError, ProbEdge,
    ProbStateId, StationaryBuild, Q,
};
use filament_exact::{Integer, IntegerArithmetic};

#[cfg(feature = "test-support")]
thread_local! {
    static COUNTS: std::cell::Cell<StationaryCounts> = std::cell::Cell::new(StationaryCounts::default());
    static ANSWER: std::cell::Cell<Option<Option<Q>>> = const { std::cell::Cell::new(None) };
}

/// Work actually consumed by the stationary candidate on the calling thread.
#[cfg(feature = "test-support")]
#[derive(Clone, Copy, Default, Debug)]
pub struct StationaryCounts {
    /// Required selections reaching dispatch.
    pub attempted: usize,
    /// Selections that can bypass the full ordered limit check.
    pub eligible: usize,
    /// Closed transfers admitted to the integer power operation.
    pub admitted: usize,
    /// Required selections refused without a certified result.
    pub unsupported: usize,
    /// Ordered runs required for a potentially binding logical limit.
    pub ordered: usize,
    /// First condition which prevented a direct transfer, if any.
    pub ordered_reason: Option<&'static str>,
    /// Independently enumerated source distributions consumed by the producer.
    pub distributions: usize,
    /// Number of time steps represented by admitted transfers.
    pub logical_steps: u64,
    /// Integer products completed across both power chains.
    pub integer_products: usize,
    /// Exact root pairs computed before checking.
    pub answers: usize,
}

#[cfg(feature = "test-support")]
impl StationaryCounts {
    /// Observe the actual producer root without selecting a different route.
    /// An ordered calculation is never a stationary answer.
    pub fn observe_public_root<T>(run: impl FnOnce() -> T) -> (T, Option<Q>) {
        // Capturing a result never changes the selected construction.
        struct Reset;
        impl Drop for Reset {
            fn drop(&mut self) {
                ANSWER.set(None);
            }
        }
        ANSWER.with(|answer| {
            let active = answer.take();
            if active.is_some() {
                answer.set(active);
                panic!("nested observation of a stationary root");
            }
            answer.set(Some(None));
        });
        let _reset = Reset;
        let result = run();
        (result, ANSWER.take().flatten())
    }

    /// Run the same producer power in isolation for the accounting control.
    pub fn experimental_power(base: &Rational, n: u64, item: &ItemExec<'_>) -> Result<Q, Fail> {
        power(base, n, item)
    }

    /// Return and clear this thread's counts.
    pub fn take() -> Self {
        COUNTS.take()
    }
    pub(super) fn observe(f: impl FnOnce(&mut Self)) {
        let mut counts = COUNTS.get();
        f(&mut counts);
        COUNTS.set(counts);
    }
}

pub(super) fn unsupported(claim: fsl_replay::ClaimRef<'_>) -> EngineReport {
    #[cfg(feature = "test-support")]
    StationaryCounts::observe(|counts| counts.unsupported += 1);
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

/// A conservative screen cannot issue a limit stop. Where a logical
/// resource can bind, the original route determines the first denial.
#[implements("FR-741-AC-13", "FR-741-AC-18")]
pub(super) fn can_summarize(cx: &ProductCx<'_>) -> bool {
    let Some(n) = horizon(cx.claim) else {
        return false;
    };
    let limits = &cx.limits;
    let scalar = limits
        .max_rational_bits
        .min(cx.exec.bounds().limits().integer_bits);
    // The healthy initial state and n healthy successors share one decided
    // fault. Each of the n expanded states has four edges. At time zero only
    // the initial observation is read. No overflow may count as admission.
    let states = n.checked_add(if n == 0 { 1 } else { 2 });
    let edges = n.checked_mul(4);
    // The two 25-bit half shares yield a prefix one bit wider than the
    // root. Allow double-width arithmetic and a 64-bit comparison operand.
    let width = n.checked_mul(64).and_then(|bits| bits.checked_add(128));
    let reason = if n > 1000
        || !matches!(cx.claim.form(),
        ProbForm::Probability { bound: Bound::AtLeast(bound), .. } if bound.max_part_bits() <= 64)
    {
        Some("template")
    } else if states
        .and_then(|v| usize::try_from(v).ok())
        .is_none_or(|v| v > limits.model.limits.max_states)
    {
        Some("states")
    } else if edges
        .and_then(|v| usize::try_from(v).ok())
        .is_none_or(|v| v > limits.model.limits.max_transitions)
    {
        Some("transitions")
    } else if n
        .checked_add(2)
        .is_none_or(|v| v > limits.model.max_automaton_states)
    {
        Some("automaton")
    } else if width.is_none_or(|v| v > scalar) {
        Some("scalar")
    } else if limits.max_state_edge_visits
        < crate::exact_probabilistic::ExactProbLimits::default().max_state_edge_visits
    {
        Some("visits")
    } else {
        None
    };
    let eligible = reason.is_none();
    #[cfg(feature = "test-support")]
    StationaryCounts::observe(|counts| {
        counts.eligible += usize::from(eligible);
        counts.ordered += usize::from(!eligible);
        counts.ordered_reason = counts.ordered_reason.or(reason);
    });
    eligible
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
    let product = exec.integer_arithmetic(IntegerArithmetic::Multiply(a, b))?;
    #[cfg(feature = "test-support")]
    StationaryCounts::observe(|counts| counts.integer_products += 1);
    Ok(product)
}

// Base is already reduced. Square each component and, for a set bit,
// multiply it by the corresponding base component. Normalize only once.
fn power(base: &Rational, n: u64, exec: &ItemExec<'_>) -> Result<Q, Fail> {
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
        Ok(ordered @ StationaryBuild::Ordered(..)) => {
            #[cfg(feature = "test-support")]
            StationaryCounts::observe(|counts| {
                counts.ordered += 1;
                counts.ordered_reason = Some("ordered-funding");
            });
            Ok(ordered)
        }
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
    let (edges, fault, retained_bytes) = match layer {
        StationaryBuild::Layer {
            fault,
            edges,
            retained_bytes,
            ..
        } => (edges, fault.map(|(id, _)| id), retained_bytes),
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
        _ => return unsupported(cx.claim),
    };
    let _retained = match exec.kernel(exec.storage().reserve(retained_bytes)) {
        Ok(lease) => lease,
        Err(error) => return failure(candidate::arithmetic_error(error)),
    };
    let base = match fault {
        Some(id) if n > 0 => match transfer(&edges, id, exec) {
            Ok(Some(base)) => base,
            Ok(None) => return unsupported(cx.claim),
            Err(error) => return failure(candidate::arithmetic_error(error)),
        },
        None if n == 0 => match exec.one() {
            Ok(one) => one,
            Err(error) => return failure(candidate::arithmetic_error(error)),
        },
        _ => return unsupported(cx.claim),
    };
    drop(construction);
    #[cfg(feature = "test-support")]
    StationaryCounts::observe(|counts| {
        counts.admitted += 1;
        counts.distributions += if n == 0 { 0 } else { 2 };
        counts.logical_steps += n;
    });
    accounting::bounded_solver(accounting, &cx.limits);
    let solving = super::super::AnalyzePhase::ExactRationalSolve.begin(cx.phases);
    let accounted = match stationary_accounting(&edges, fault, n, exec) {
        Ok(values) => values,
        Err(error) => return bounded_solve_failure(error, &cx.limits, cx.subject(), exec),
    };
    let value = match power(&base, n, exec) {
        Ok(value) => value,
        Err(error) => return failure(candidate::arithmetic_error(error)),
    };
    if accounted.first() != Some(&value) {
        return broken();
    }
    drop(solving);
    let ProbForm::Probability {
        bound: Bound::AtLeast(bound),
        ..
    } = &cx.claim.form()
    else {
        return unsupported(cx.claim);
    };
    let holds = match exec.ge(&value, bound) {
        Ok(holds) => holds,
        Err(error) => return failure(candidate::arithmetic_error(error)),
    };
    drop(through_answer);
    #[cfg(feature = "test-support")]
    {
        StationaryCounts::observe(|counts| counts.answers += 1);
        if ANSWER.take().is_some() {
            ANSWER.set(Some(Some(value.clone())));
        }
    }
    if !holds {
        return unsupported(cx.claim);
    }
    // FR-412 still requires full product coverage. Do not publish an
    // unverified root or manufacture a legacy proof from the single layer.
    unsupported(cx.claim)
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
