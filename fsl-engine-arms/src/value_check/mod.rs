// SPDX-License-Identifier: AGPL-3.0-or-later
//! The `value-validity` check arm (FSpec FR-483, FR-484): decide a claim over
//! a checked package by evaluating every assignment of its function's
//! parameters in their finite domains through the native evaluator.
//!
//! * A `clause` (a `Boolean` function's own claim) is `proved` with basis
//!   `exhaustive` and certification `uncertified` when it holds at every
//!   assignment, and `refuted` at the first assignment where it is false or
//!   undefined, once the native replay reproduces that violation.
//! * A `scalar-operation` is `refuted` when the evaluation stops undefined at
//!   its occurrence or its observed value is outside the selected result
//!   bound. A reached occurrence with an admitted value counts as `holds`;
//!   an assignment that does not reach it is not decisive. If no assignment
//!   observes the occurrence, the arm establishes no proof; this can result
//!   from a vacuous path or an earlier undefined expression masking the site.
//! * The `max_cases` budget charges one case for each parameter assignment
//!   and each function-body evaluation, including replay. Reaching it before
//!   enumeration is complete is `incomplete` `limit-reached`.
//!
//! `fsl-analyze::analyze::value_item` is the only constructor of the arm's work.

pub mod manifest;

use ix_trace_rs::implements;
use std::num::NonZeroU64;

use filament_exact::{Cancel, Value};
use filament_exact::{Integer, IntegerInterval};
use filament_semantic_value::catalog::InternalFault;
use fsl_foundation::budget::BudgetStop;
use fsl_replay_base::outcome::label::Stop;
use fsl_replay_base::proof_result::claim_forms::ClaimForm;
use fsl_replay_base::proof_result::ValueCheckUnsupported;
use fsl_replay_base::value_check::vocabulary::{ParameterDomain, ValueCheckVerdict, Violation};

/// The value-validity producer's specialization of replay's base outcome frame.
pub type ValueOutcome<E> =
    fsl_replay_base::outcome::engine::ValueOutcome<Box<E>, Stop, ClaimForm, ValueCheckUnsupported>;

/// Why the arm settles without a check.
#[derive(Debug)]
pub enum ValueRefusal {
    /// A parameter is the mathematical `Integer` with no bound.
    RequiresBound,
    /// The form or an element it reads lies outside what the arm decides.
    Unsupported(ClaimForm, ValueCheckUnsupported),
    /// A broken invariant.
    Fault(InternalFault),
}

/// The complete native service the producer's higher selection owner supplies.
///
/// Implementations are trusted producer capabilities. Replay evidence alone
/// does not bind an arbitrary implementation to the current target's context.
pub trait ValueTargetService {
    /// The native replay evidence retained by the higher selection owner.
    type Evidence;

    /// The selected claim form.
    fn form(&self) -> ClaimForm;

    /// Borrow the parameter domains in their declared order.
    fn parameter_domains(&self) -> impl Iterator<Item = &ParameterDomain> + '_;

    /// Whether the assignment fits this target's native domains.
    fn admits(&self, assignment: &[Value]) -> bool;

    /// Evaluate with the remaining function-body case budget.
    ///
    /// # Errors
    /// Preserves the native evaluator's invariant faults.
    fn evaluate_with_case_budget(
        &self,
        assignment: &[Value],
        cancel: &Cancel,
        function_case_limit: u64,
    ) -> Result<(ValueCheckVerdict, u64), InternalFault>;

    /// Replay the expected violation with the remaining function-body budget.
    ///
    /// # Errors
    /// Preserves the native replay's invariant faults.
    fn replay_with_case_budget(
        &self,
        assignment: &[Value],
        expected: &Violation,
        cancel: &Cancel,
        function_case_limit: u64,
    ) -> Result<(Option<Self::Evidence>, u64, bool), InternalFault>;
}

/// One value-validity request item: the claim's target and its case budget.
pub struct ValueRequest<T> {
    /// The claim's target, with the item's bounds applied.
    pub target: T,
    /// The item's `check.limits.max_cases`; absent takes the default the
    /// candidate's descriptor publishes under `bounds.max_cases`.
    pub max_cases: Option<NonZeroU64>,
    /// A candidate violation an external source reports for the claim (an
    /// engine's counterexample). The arm confirms it by the native replay
    /// before it reports `refuted`, and a candidate the replay does not
    /// reproduce is `inconclusive` `replay-parity` (FSpec FR-483
    /// "Counterexample and evidence kind"). Absent, the arm searches the
    /// domain itself.
    pub reported: Option<fsl_replay_base::value_check::vocabulary::Assignment>,
}

/// What one evaluated assignment means for the search.
#[derive(Debug, Eq, PartialEq)]
pub(crate) enum Step {
    /// The goal holds there, or the evaluation showed nothing against it.
    Continue,
    /// The goal is violated there.
    Violated(fsl_replay_base::value_check::vocabulary::Violation),
    /// A scalar-operation occurrence was not reached in this assignment.
    NotReached,
    /// The evaluation was stopped.
    Stop(BudgetStop),
    /// A called function body is outside the checked package closure.
    CallNotEvaluable,
    /// The remaining item case budget could not admit another function body.
    CaseLimit,
    /// The evaluator refused: the arm cannot decide the claim.
    Refuse,
    /// The goal is undefined where the package names no single occurrence:
    /// the arm cannot report the violation and does not claim the goal.
    Unlocated,
}

/// The step a verdict is. A refused evaluation is never a held goal.
pub(crate) fn judge(verdict: ValueCheckVerdict) -> Step {
    match verdict {
        ValueCheckVerdict::Holds => Step::Continue,
        ValueCheckVerdict::NotDecisive => Step::NotReached,
        ValueCheckVerdict::Violated(violation) => Step::Violated(violation),
        ValueCheckVerdict::Stopped(stop) => Step::Stop(stop),
        ValueCheckVerdict::CallNotEvaluable => Step::CallNotEvaluable,
        ValueCheckVerdict::CaseLimit => Step::CaseLimit,
        ValueCheckVerdict::Refused => Step::Refuse,
        ValueCheckVerdict::Unlocated => Step::Unlocated,
    }
}

/// The outcome of a replay: `refuted` when the native replay reproduced the
/// violation, `replay-parity` when it did not (FSpec FR-483 "Counterexample
/// and evidence kind"). The parity branch is defence in depth: the arm's own
/// search and its replay share one evaluator, so only a reported candidate
/// (or an evaluator that is not deterministic) reaches it.
#[doc(hidden)]
#[implements("FSpec-FR-483-AC-3")]
pub fn replayed<E>(reproduced: Option<E>) -> ValueOutcome<E> {
    match reproduced {
        Some(reproduced) => ValueOutcome::Refuted(Box::new(reproduced)),
        None => ValueOutcome::ReplayParity,
    }
}

/// Replay `violation` at `assignment` natively and settle by the result.
#[implements("FSpec-FR-483-AC-3")]
fn reproduce<T: ValueTargetService>(
    target: &T,
    assignment: &[Value],
    violation: &fsl_replay_base::value_check::vocabulary::Violation,
    cancel: &Cancel,
    budget: u64,
    used: u64,
) -> Result<(ValueOutcome<T::Evidence>, u64), ValueRefusal> {
    let remaining = budget.saturating_sub(used);
    if remaining == 0 {
        return Ok((ValueOutcome::MaxCases(budget), 0));
    }
    target
        .replay_with_case_budget(assignment, violation, cancel, remaining)
        .map(|(reproduced, body_cases, exhausted)| {
            if exhausted {
                (ValueOutcome::MaxCases(budget), body_cases)
            } else {
                (replayed(reproduced), body_cases)
            }
        })
        .map_err(ValueRefusal::Fault)
}

/// Confirm a candidate violation an external source reports: `refuted` only
/// when the evaluator violates the goal at it, `replay-parity` otherwise.
#[doc(hidden)]
#[implements("FSpec-FR-483-AC-3")]
pub fn confirm_reported<T: ValueTargetService>(
    target: &T,
    reported: &[Value],
    cancel: &Cancel,
    budget: u64,
) -> Result<(ValueOutcome<T::Evidence>, u64), ValueRefusal> {
    // A candidate that is no assignment of the target (wrong arity, type or
    // outside its domain) is not a violation the native replay can
    // reproduce: `replay-parity`, never a fault.
    if !target.admits(reported) {
        return Ok((ValueOutcome::ReplayParity, 0));
    }
    let (verdict, body_cases) = target
        .evaluate_with_case_budget(reported, cancel, budget.saturating_sub(1))
        .map_err(ValueRefusal::Fault)?;
    match judge(verdict) {
        Step::Violated(violation) => {
            reproduce(target, reported, &violation, cancel, budget, 1 + body_cases)
                .map(|(outcome, replay_cases)| (outcome, body_cases + replay_cases))
        }
        Step::Continue | Step::NotReached | Step::Unlocated => {
            Ok((ValueOutcome::ReplayParity, body_cases))
        }
        Step::Stop(BudgetStop::Limit(limit)) => {
            Ok((ValueOutcome::Stopped(Stop::Limit(limit)), body_cases))
        }
        Step::Stop(BudgetStop::Accounting(incomplete)) => {
            Ok((ValueOutcome::Stopped(Stop::Meter(incomplete)), body_cases))
        }
        Step::Stop(BudgetStop::Cancelled(source)) => {
            Ok((ValueOutcome::Stopped(Stop::Cancelled(source)), body_cases))
        }
        Step::Stop(BudgetStop::NotHeld(_)) => Err(ValueRefusal::Fault(InternalFault::new(
            "FR-255",
            "a-value-check-charges-a-held-budget-row",
        ))),
        Step::CaseLimit => Ok((ValueOutcome::MaxCases(budget), body_cases)),
        Step::CallNotEvaluable => Err(ValueRefusal::Unsupported(
            target.form(),
            ValueCheckUnsupported::CallNotEvaluable,
        )),
        Step::Refuse => Err(ValueRefusal::Unsupported(
            target.form(),
            ValueCheckUnsupported::EvaluationRefused,
        )),
    }
}

/// One parameter's position in the enumeration: the values it has left and
/// the one it holds. Values are produced one at a time, so a domain of any
/// size costs a position, never its extent.
struct Digit {
    first: Value,
    values: Box<dyn Iterator<Item = Value>>,
    current: Value,
}

/// The integer values of `interval`, in ascending order.
#[implements("FSpec-FR-484-AC-1")]
fn integers(interval: &IntegerInterval) -> impl Iterator<Item = Integer> {
    let upper = interval.upper().clone();
    let mut next = Some(interval.lower().clone());
    std::iter::from_fn(move || {
        let current = next.take()?;
        if current > upper {
            return None;
        }
        next = Some(current.add(&Integer::one()));
        Some(current)
    })
}

/// The iterator over `domain`'s values, in order.
#[implements("FSpec-FR-484-AC-1")]
fn values(domain: &ParameterDomain) -> Box<dyn Iterator<Item = Value>> {
    match domain {
        ParameterDomain::Integers(Some(interval)) => {
            Box::new(integers(interval).map(Value::Integer))
        }
        ParameterDomain::Boolean => {
            Box::new([Value::Boolean(false), Value::Boolean(true)].into_iter())
        }
        ParameterDomain::Values(values) => Box::new(values.clone().into_iter()),
        ParameterDomain::Union(cases) => Box::new(UnionValues::new(cases.clone())),
        ParameterDomain::Integers(None)
        | ParameterDomain::Unbounded
        | ParameterDomain::Unsupported(_) => Box::new(std::iter::empty()),
    }
}

impl Digit {
    /// The first position of `domain`; `None` when it holds no value.
    fn first(domain: &ParameterDomain) -> Option<Self> {
        let mut values = values(domain);
        let current = values.next()?;
        Some(Self {
            first: current.clone(),
            values,
            current,
        })
    }

    /// Move to the next value; `false` after the last, when the digit is
    /// back at its first value.
    fn advance(&mut self, domain: &ParameterDomain) -> bool {
        if let Some(next) = self.values.next() {
            self.current = next;
            return true;
        }
        self.values = values(domain);
        self.values.next();
        self.current = self.first.clone();
        false
    }
}

/// A lazy product of a union's member payload domains. The checked union
/// remains ordered by its declaration; each member's last payload position
/// advances fastest.
struct UnionValues {
    cases: Vec<(filament_exact::UnionMember, Vec<ParameterDomain>)>,
    case: usize,
    digits: Option<Vec<Digit>>,
}

impl UnionValues {
    fn new(cases: Vec<(filament_exact::UnionMember, Vec<ParameterDomain>)>) -> Self {
        let mut values = Self {
            cases,
            case: 0,
            digits: None,
        };
        values.start_case();
        values
    }

    fn start_case(&mut self) {
        while let Some((_, domains)) = self.cases.get(self.case) {
            let Some(digits) = domains.iter().map(Digit::first).collect() else {
                self.case += 1;
                continue;
            };
            self.digits = Some(digits);
            return;
        }
        self.digits = None;
    }
}

impl Iterator for UnionValues {
    type Item = Value;

    fn next(&mut self) -> Option<Self::Item> {
        let (member, domains) = self.cases.get(self.case)?;
        let digits = self.digits.as_mut()?;
        let payload = digits.iter().map(|digit| digit.current.clone()).collect();
        let value = filament_exact::UnionValue::from_admitted(member.clone(), payload);
        let mut advanced = false;
        for at in (0..digits.len()).rev() {
            if digits[at].advance(&domains[at]) {
                advanced = true;
                break;
            }
        }
        if !advanced {
            self.case += 1;
            self.start_case();
        }
        Some(value)
    }
}

/// Decide `request` (FSpec FR-483, FR-484) under the case budget `budget`.
///
/// # Errors
///
/// [`ValueRefusal`] when the item settles without a check.
#[implements("FSpec-FR-483-AC-3")]
pub fn check_value<T: ValueTargetService>(
    request: &ValueRequest<T>,
    budget: NonZeroU64,
    cancel: &Cancel,
) -> Result<ValueOutcome<T::Evidence>, ValueRefusal> {
    check_target(&request.target, request.reported.as_deref(), budget, cancel)
}

/// Run the real native finite-value checker over an already admitted borrowed target.
/// Test providers use this seam to decorate the actual checker instead of scripting verdicts.
///
/// # Errors
/// Preserves the native domain, evaluation and budget refusal.
#[cfg(feature = "test-support")]
#[implements("FSpec-FR-483-AC-3")]
pub fn check_value_target<T: ValueTargetService>(
    target: &T,
    budget: NonZeroU64,
    cancel: &Cancel,
) -> Result<ValueOutcome<T::Evidence>, ValueRefusal> {
    check_target(target, None, budget, cancel)
}

#[implements("FSpec-FR-483-AC-3")]
fn check_target<T: ValueTargetService>(
    target: &T,
    reported: Option<&[Value]>,
    budget: NonZeroU64,
    cancel: &Cancel,
) -> Result<ValueOutcome<T::Evidence>, ValueRefusal> {
    let form = target.form();
    let budget = budget.get();
    let domains: Vec<&ParameterDomain> = target.parameter_domains().collect();
    if domains
        .iter()
        .any(|d| matches!(d, ParameterDomain::Unbounded))
    {
        return Err(ValueRefusal::RequiresBound);
    }
    if domains
        .iter()
        .any(|d| matches!(d, ParameterDomain::Unsupported(_)))
    {
        return Err(ValueRefusal::Unsupported(
            form,
            ValueCheckUnsupported::ParameterDomain,
        ));
    }
    let Some(mut digits) = domains
        .iter()
        .map(|domain| Digit::first(domain))
        .collect::<Option<Vec<_>>>()
    else {
        return Ok(ValueOutcome::Vacuous);
    };
    let mut cases = 0_u64;
    let mut checked_cases = 0_u64;
    if let Some(reported) = reported {
        let (outcome, _) = confirm_reported(target, reported, cancel, budget)?;
        return Ok(outcome);
    }
    loop {
        if cases >= budget {
            return Ok(ValueOutcome::MaxCases(budget));
        }
        cases += 1;
        let assignment: Vec<Value> = digits.iter().map(|d| d.current.clone()).collect();
        let (verdict, body_cases) = target
            .evaluate_with_case_budget(&assignment, cancel, budget - cases)
            .map_err(ValueRefusal::Fault)?;
        cases += body_cases;
        match judge(verdict) {
            Step::Continue => checked_cases += 1,
            Step::NotReached => {}
            Step::Violated(violation) => {
                let (outcome, _) =
                    reproduce(target, &assignment, &violation, cancel, budget, cases)?;
                return Ok(outcome);
            }
            Step::Stop(BudgetStop::Limit(limit)) => {
                return Ok(ValueOutcome::Stopped(Stop::Limit(limit)))
            }
            Step::Stop(BudgetStop::Accounting(incomplete)) => {
                return Ok(ValueOutcome::Stopped(Stop::Meter(incomplete)))
            }
            Step::Stop(BudgetStop::Cancelled(source)) => {
                return Ok(ValueOutcome::Stopped(Stop::Cancelled(source)))
            }
            Step::Stop(BudgetStop::NotHeld(_)) => {
                return Err(ValueRefusal::Fault(InternalFault::new(
                    "FR-255",
                    "a-value-check-charges-a-held-budget-row",
                )))
            }
            Step::CaseLimit => return Ok(ValueOutcome::MaxCases(budget)),
            Step::CallNotEvaluable => {
                return Err(ValueRefusal::Unsupported(
                    form,
                    ValueCheckUnsupported::CallNotEvaluable,
                ))
            }
            // A violation that cannot be named is not a pass: the claim is
            // undecided (`solver-inconclusive`, an element the arm does not
            // cover).
            Step::Unlocated => return Ok(ValueOutcome::Undecided),
            Step::Refuse => {
                return Err(ValueRefusal::Unsupported(
                    form,
                    ValueCheckUnsupported::EvaluationRefused,
                ))
            }
        }
        // Advance the odometer, the last parameter fastest.
        let mut at = digits.len();
        loop {
            if at == 0 {
                return Ok(match form {
                    ClaimForm::Clause => ValueOutcome::Proved { cases },
                    ClaimForm::ScalarOperation if checked_cases == 0 => ValueOutcome::Vacuous,
                    ClaimForm::ScalarOperation => ValueOutcome::Proved { cases },
                });
            }
            at -= 1;
            if digits[at].advance(domains[at]) {
                break;
            }
        }
    }
}

/// The record a refuted item keeps: the reproduced violation.
#[derive(Debug)]
pub struct ValueCounterexample<E> {
    /// The claim's `{node, occurrence}`.
    pub claim: filament_semantic_value::provenance::OccurrenceKey,
    /// The parameters' node identities, in the order of the assignment.
    pub parameters: Vec<filament_exact::NodeKey>,
    /// The reproduced violation.
    pub reproduced: E,
}

/// What the arm reports for one item.
#[doc(hidden)]
pub enum ValueReport<E> {
    /// The arm's finding, with the counterexample's identity.
    Found(
        ValueOutcome<E>,
        Vec<filament_exact::NodeKey>,
        filament_semantic_value::provenance::OccurrenceKey,
    ),
    /// An arm `unsupported` outcome.
    Unsupported(ClaimForm, ValueCheckUnsupported),
}

#[cfg(test)]
mod tests {
    use super::*;
    use filament_exact::CancelCause;
    use fsl_replay_base::value_check::vocabulary::Violation;
    use ix_trace_rs::trace;

    /// A verdict is a step: a refused evaluation is never a held goal, a
    /// stop is never a pass, and a violation keeps the violation it found.
    #[test]
    fn a_verdict_is_judged_without_turning_a_refusal_or_a_stop_into_a_pass() {
        assert_eq!(judge(ValueCheckVerdict::Holds), Step::Continue);
        assert_eq!(judge(ValueCheckVerdict::NotDecisive), Step::NotReached);
        assert_eq!(judge(ValueCheckVerdict::Refused), Step::Refuse);
        assert_eq!(
            judge(ValueCheckVerdict::CallNotEvaluable),
            Step::CallNotEvaluable
        );
        assert_eq!(judge(ValueCheckVerdict::CaseLimit), Step::CaseLimit);
        assert_eq!(judge(ValueCheckVerdict::Unlocated), Step::Unlocated);
        let violation = Violation { undefined: None };
        assert_eq!(
            judge(ValueCheckVerdict::Violated(violation.clone())),
            Step::Violated(violation)
        );
        let stop = BudgetStop::Cancelled(CancelCause::Deadline);
        assert_eq!(
            judge(ValueCheckVerdict::Stopped(stop.clone())),
            Step::Stop(stop)
        );
    }

    /// A replay that does not reproduce is `replay-parity`, with no
    /// counterexample; one that does is `refuted`.
    #[test]
    #[trace("FSpec-FR-483-AC-3")]
    fn a_replay_that_does_not_reproduce_is_replay_parity() {
        assert!(matches!(replayed::<()>(None), ValueOutcome::ReplayParity));
    }
}
