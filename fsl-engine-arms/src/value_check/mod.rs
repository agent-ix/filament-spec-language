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

use filament_exact::{
    evaluate_integer_arithmetic, Bounds, Integer, IntegerArithmetic, Outcome, StorageBudget,
    StorageLease, UnionMember, UnionValue, Value,
};
use filament_semantic_value::catalog::InternalFault;
use fsl_eval::context::EvalContext;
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
    /// A nonportable kernel stop that cannot be represented as the value
    /// outcome's portable stop record. The original stop remains available to
    /// the caller rather than being converted into an invariant fault.
    KernelStop(filament_exact::Stop),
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
        ctx: &mut EvalContext<'_>,
        function_case_limit: u64,
    ) -> Result<(ValueCheckVerdict, u64), InternalFault>;

    /// Replay the expected violation with the remaining function-body budget.
    /// A stop of the replay is the inner `Err`, carried to the outcome.
    ///
    /// # Errors
    /// Preserves the native replay's invariant faults.
    fn replay_with_case_budget(
        &self,
        assignment: &[Value],
        expected: &Violation,
        ctx: &mut EvalContext<'_>,
        function_case_limit: u64,
    ) -> Result<Replay<Self::Evidence>, InternalFault>;
}

/// A replay's result: the evidence it reproduced or its absence, or the
/// stop that ended it; the function-body cases it evaluated; and whether the
/// case budget ran out.
pub type Replay<E> = (Result<Option<E>, Stop>, u64, bool);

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
    Stop(Stop),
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
    ctx: &mut EvalContext<'_>,
    budget: u64,
    used: u64,
) -> Result<(ValueOutcome<T::Evidence>, u64), ValueRefusal> {
    let remaining = budget.saturating_sub(used);
    if remaining == 0 {
        return Ok((ValueOutcome::MaxCases(budget), 0));
    }
    target
        .replay_with_case_budget(assignment, violation, ctx, remaining)
        .map(|(reproduced, body_cases, exhausted)| match reproduced {
            Err(stop) => (ValueOutcome::Stopped(stop), body_cases),
            Ok(_) if exhausted => (ValueOutcome::MaxCases(budget), body_cases),
            Ok(reproduced) => (replayed(reproduced), body_cases),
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
    ctx: &mut EvalContext<'_>,
    budget: u64,
) -> Result<(ValueOutcome<T::Evidence>, u64), ValueRefusal> {
    // A candidate that is no assignment of the target (wrong arity, type or
    // outside its domain) is not a violation the native replay can
    // reproduce: `replay-parity`, never a fault.
    if !target.admits(reported) {
        return Ok((ValueOutcome::ReplayParity, 0));
    }
    let (verdict, body_cases) = target
        .evaluate_with_case_budget(reported, ctx, budget.saturating_sub(1))
        .map_err(ValueRefusal::Fault)?;
    match judge(verdict) {
        Step::Violated(violation) => {
            reproduce(target, reported, &violation, ctx, budget, 1 + body_cases)
                .map(|(outcome, replay_cases)| (outcome, body_cases + replay_cases))
        }
        Step::Continue | Step::NotReached | Step::Unlocated => {
            Ok((ValueOutcome::ReplayParity, body_cases))
        }
        Step::Stop(stop) => Ok((ValueOutcome::Stopped(stop), body_cases)),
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

/// One parameter's position in the enumeration. Values are produced one at a
/// time, so a domain of any size costs a position, never its extent.
enum Digit {
    /// The held integer of an interval domain.
    Integer(Integer),
    /// The index of the held value of a `Boolean` or listed domain.
    At(usize),
    /// The held union case and its payload positions. The checked union
    /// remains ordered by its declaration; the last payload position advances
    /// fastest.
    Union { case: usize, payload: Vec<Digit> },
}

/// A position that does not belong to the domain it is read against.
fn misplaced() -> InternalFault {
    InternalFault::new("FSpec-FR-484", "a-domain-position-belongs-to-its-domain")
}

/// Why a position could not be formed or read.
enum Halt {
    /// A kernel bound or the caller's cancellation stopped the copy.
    Stop(filament_exact::Stop),
    /// A broken invariant.
    Fault(InternalFault),
}

impl From<filament_exact::Stop> for Halt {
    fn from(stop: filament_exact::Stop) -> Self {
        Self::Stop(stop)
    }
}

fn completed<T>(outcome: Outcome<T>) -> Result<T, Halt> {
    match outcome {
        Outcome::Completed(value) => Ok(value),
        Outcome::Stopped(stop) => Err(Halt::Stop(stop)),
    }
}

impl Digit {
    /// The first position of `domain`; `None` when it holds no value.
    #[implements("FSpec-FR-484-AC-1")]
    fn first(
        domain: &ParameterDomain,
        bounds: &Bounds,
        storage: &StorageBudget,
    ) -> Result<Option<Self>, Halt> {
        bounds.poll()?;
        match domain {
            ParameterDomain::Integers(Some(interval)) => Ok(Some(Self::Integer(
                interval.lower().checked_copy(bounds, storage)?,
            ))),
            ParameterDomain::Boolean => Ok(Some(Self::At(0))),
            ParameterDomain::Values(values) => Ok((!values.is_empty()).then_some(Self::At(0))),
            ParameterDomain::Union(cases) => Self::union_from(cases, 0, bounds, storage),
            ParameterDomain::Integers(None)
            | ParameterDomain::Unbounded
            | ParameterDomain::Unsupported(_) => Ok(None),
        }
    }

    /// The first positions of `domains`; `None` when one of them holds no
    /// value.
    fn firsts<'d>(
        domains: impl ExactSizeIterator<Item = &'d ParameterDomain>,
        bounds: &Bounds,
        storage: &StorageBudget,
    ) -> Result<Option<Vec<Self>>, Halt> {
        let mut digits = Vec::with_capacity(domains.len());
        for domain in domains {
            bounds.poll()?;
            let Some(digit) = Self::first(domain, bounds, storage)? else {
                return Ok(None);
            };
            digits.push(digit);
        }
        Ok(Some(digits))
    }

    /// The first case at or after `case` whose payload domains all hold a
    /// value.
    fn union_from(
        cases: &[(UnionMember, Vec<ParameterDomain>)],
        mut case: usize,
        bounds: &Bounds,
        storage: &StorageBudget,
    ) -> Result<Option<Self>, Halt> {
        while let Some((_, domains)) = cases.get(case) {
            bounds.poll()?;
            if let Some(payload) = Self::firsts(domains.iter(), bounds, storage)? {
                return Ok(Some(Self::Union { case, payload }));
            }
            case += 1;
        }
        Ok(None)
    }

    /// Move to the next value of `domain`; `false` after the last, when the
    /// digit is back at its first value.
    #[implements("FSpec-FR-484-AC-1")]
    fn advance(
        &mut self,
        domain: &ParameterDomain,
        bounds: &Bounds,
        storage: &StorageBudget,
    ) -> Result<bool, Halt> {
        bounds.poll()?;
        match (self, domain) {
            (Self::Integer(current), ParameterDomain::Integers(Some(interval))) => {
                if *current < *interval.upper() {
                    *current = completed(evaluate_integer_arithmetic(
                        IntegerArithmetic::Add(&*current, &Integer::one()),
                        None,
                        bounds,
                        storage,
                    ))?;
                    return Ok(true);
                }
                *current = interval.lower().checked_copy(bounds, storage)?;
                Ok(false)
            }
            (Self::At(at), ParameterDomain::Boolean) => Ok(Self::step(at, 2)),
            (Self::At(at), ParameterDomain::Values(values)) => Ok(Self::step(at, values.len())),
            (this @ Self::Union { .. }, ParameterDomain::Union(cases)) => {
                let Self::Union { case, payload } = this else {
                    return Err(Halt::Fault(misplaced()));
                };
                let domains = &cases.get(*case).ok_or_else(|| Halt::Fault(misplaced()))?.1;
                for (digit, domain) in payload.iter_mut().zip(domains).rev() {
                    bounds.poll()?;
                    if digit.advance(domain, bounds, storage)? {
                        return Ok(true);
                    }
                }
                if let Some(next) = Self::union_from(cases, *case + 1, bounds, storage)? {
                    *this = next;
                    return Ok(true);
                }
                *this = Self::union_from(cases, 0, bounds, storage)?
                    .ok_or_else(|| Halt::Fault(misplaced()))?;
                Ok(false)
            }
            _ => Err(Halt::Fault(misplaced())),
        }
    }

    /// Step a listed position of `len` values, wrapping to the first.
    fn step(at: &mut usize, len: usize) -> bool {
        if *at + 1 < len {
            *at += 1;
            return true;
        }
        *at = 0;
        false
    }

    /// The value this position holds in `domain`, copied under the caller's
    /// bounds.
    fn value(
        &self,
        domain: &ParameterDomain,
        bounds: &Bounds,
        storage: &StorageBudget,
    ) -> Result<Value, Halt> {
        match (self, domain) {
            (Self::Integer(current), ParameterDomain::Integers(Some(_))) => {
                Ok(Value::Integer(current.checked_copy(bounds, storage)?))
            }
            (Self::At(at), ParameterDomain::Boolean) => Ok(Value::Boolean(*at == 1)),
            (Self::At(at), ParameterDomain::Values(values)) => Ok(values
                .get(*at)
                .ok_or_else(|| Halt::Fault(misplaced()))?
                .checked_copy(bounds, storage)?),
            (Self::Union { case, payload }, ParameterDomain::Union(cases)) => {
                let (member, domains) = cases.get(*case).ok_or_else(|| Halt::Fault(misplaced()))?;
                let values = Self::values(payload, domains.iter(), bounds, storage)?;
                completed(UnionValue::construct_admitted(
                    member.clone(),
                    values,
                    bounds,
                    storage,
                ))
            }
            _ => Err(Halt::Fault(misplaced())),
        }
    }

    /// The values `digits` hold in `domains`, in order.
    fn values<'d>(
        digits: &[Self],
        domains: impl Iterator<Item = &'d ParameterDomain>,
        bounds: &Bounds,
        storage: &StorageBudget,
    ) -> Result<Vec<Value>, Halt> {
        let mut values = Vec::with_capacity(digits.len());
        for (digit, domain) in digits.iter().zip(domains) {
            bounds.poll()?;
            values.push(digit.value(domain, bounds, storage)?);
        }
        Ok(values)
    }
}

/// Settle on `halt`: a kernel stop is carried as the outcome's stop record,
/// never read as a verdict.
fn halted<E>(halt: Halt, ctx: &EvalContext<'_>) -> Result<ValueOutcome<E>, ValueRefusal> {
    match halt {
        Halt::Stop(stop) => ctx
            .portable_stop(stop, None)
            .map(|record| ValueOutcome::Stopped(Stop::Stopped(record)))
            .map_err(|fsl_foundation::stop_record::NotAStop(stop)| {
                ValueRefusal::KernelStop(stop)
            }),
        Halt::Fault(fault) => Err(ValueRefusal::Fault(fault)),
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
    ctx: &mut EvalContext<'_>,
) -> Result<ValueOutcome<T::Evidence>, ValueRefusal> {
    check_target(&request.target, request.reported.as_deref(), budget, None, ctx)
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
    ctx: &mut EvalContext<'_>,
) -> Result<ValueOutcome<T::Evidence>, ValueRefusal> {
    check_target(target, None, budget, None, ctx)
}

/// Look for demand of an independently proved scalar obligation under the
/// native case budget. Exhausting its finite domains can establish vacuity.
/// Mathematical Integer probes include -1, 0, 1 and authored boundary
/// literals and their immediate neighbors. Reaching the site on a probe
/// establishes demand while exhausting these probes leaves demand undecided.
///
/// # Errors
/// The native domain, evaluation or budget refusal.
#[implements("FSpec-FR-483-AC-2", "FR-1065-AC-10")]
pub fn check_proved_value_target<T: ValueTargetService>(
    target: &T,
    budget: NonZeroU64,
    demand_boundaries: &[Option<&Integer>],
    ctx: &mut EvalContext<'_>,
) -> Result<ValueOutcome<T::Evidence>, ValueRefusal> {
    check_target(target, None, budget, Some(demand_boundaries), ctx)
}

/// Candidate mathematical integers for a native demand search. Fund the
/// buffer before filling it and use the caller's exact arithmetic bounds.
fn demand_probe(
    boundaries: &[Option<&Integer>],
    bounds: &Bounds,
    storage: &StorageBudget,
) -> Result<(ParameterDomain, StorageLease), Halt> {
    let count = boundaries.iter().flatten().count();
    let capacity = count.saturating_mul(3).saturating_add(3);
    let bytes = filament_exact::length_amount(capacity.saturating_mul(std::mem::size_of::<Value>()));
    let lease = storage.reserve(bytes)?;
    let mut values = Vec::with_capacity(capacity);
    values.extend([-1_i64, 0, 1].map(|value| Value::Integer(Integer::from(value))));
    for &boundary in boundaries.iter().flatten() {
        for offset in [-1_i64, 0, 1] {
            let value = completed(evaluate_integer_arithmetic(
                IntegerArithmetic::Add(boundary, &Integer::from(offset)),
                None,
                bounds,
                storage,
            ))?;
            if !values.iter().any(|held| matches!(held, Value::Integer(held) if held == &value)) {
                values.push(Value::Integer(value));
            }
        }
    }
    Ok((ParameterDomain::Values(values), lease))
}

#[implements("FSpec-FR-483-AC-3")]
fn check_target<T: ValueTargetService>(
    target: &T,
    reported: Option<&[Value]>,
    budget: NonZeroU64,
    demand_boundaries: Option<&[Option<&Integer>]>,
    ctx: &mut EvalContext<'_>,
) -> Result<ValueOutcome<T::Evidence>, ValueRefusal> {
    let form = target.form();
    let budget = budget.get();
    let bounds = ctx.bounds();
    let storage = ctx.builder().clone();
    let mut domains = Vec::new();
    let mut requires_bound = false;
    let mut unsupported_domain = false;
    for domain in target.parameter_domains() {
        if let Err(stop) = bounds.poll() {
            return halted(Halt::Stop(stop), ctx);
        }
        requires_bound |= matches!(domain, ParameterDomain::Unbounded);
        unsupported_domain |= matches!(domain, ParameterDomain::Unsupported(_));
        domains.push(domain);
    }
    if requires_bound && demand_boundaries.is_none() {
        return Err(ValueRefusal::RequiresBound);
    }
    if unsupported_domain {
        return Err(ValueRefusal::Unsupported(
            form,
            ValueCheckUnsupported::ParameterDomain,
        ));
    }
    let probe = match demand_boundaries.filter(|_| requires_bound) {
        Some(boundaries) => match demand_probe(boundaries, bounds, &storage) {
            Ok(probe) => Some(probe),
            Err(halt) => return halted(halt, ctx),
        },
        None => None,
    };
    if let Some((probe, _)) = &probe {
        for domain in &mut domains {
            if matches!(domain, ParameterDomain::Unbounded) {
                *domain = probe;
            }
        }
    }
    let mut digits = match Digit::firsts(domains.iter().copied(), bounds, &storage) {
        Ok(Some(digits)) => digits,
        Ok(None) => return Ok(ValueOutcome::Vacuous),
        Err(halt) => return halted(halt, ctx),
    };
    let mut cases = 0_u64;
    let mut checked_cases = 0_u64;
    if let Some(reported) = reported {
        let (outcome, _) = confirm_reported(target, reported, ctx, budget)?;
        return Ok(outcome);
    }
    loop {
        if let Err(stop) = bounds.poll() {
            return halted(Halt::Stop(stop), ctx);
        }
        if cases >= budget {
            return Ok(ValueOutcome::MaxCases(budget));
        }
        cases += 1;
        let assignment = match Digit::values(&digits, domains.iter().copied(), bounds, &storage) {
            Ok(assignment) => assignment,
            Err(halt) => return halted(halt, ctx),
        };
        let (verdict, body_cases) = target
            .evaluate_with_case_budget(&assignment, ctx, budget - cases)
            .map_err(ValueRefusal::Fault)?;
        cases += body_cases;
        match judge(verdict) {
            Step::Continue if demand_boundaries.is_some() => return Ok(ValueOutcome::Proved { cases }),
            Step::Continue => checked_cases += 1,
            Step::NotReached => {}
            Step::Violated(violation) => {
                let (outcome, _) = reproduce(target, &assignment, &violation, ctx, budget, cases)?;
                return Ok(outcome);
            }
            Step::Stop(stop) => return Ok(ValueOutcome::Stopped(stop)),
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
        let mut advanced = false;
        for (digit, domain) in digits.iter_mut().zip(&domains).rev() {
            if let Err(stop) = bounds.poll() {
                return halted(Halt::Stop(stop), ctx);
            }
            match digit.advance(domain, bounds, &storage) {
                Ok(true) => {
                    advanced = true;
                    break;
                }
                Ok(false) => {}
                Err(halt) => return halted(halt, ctx),
            }
        }
        if !advanced {
            if probe.is_some() {
                return Ok(ValueOutcome::Undecided);
            }
            return Ok(match form {
                ClaimForm::Clause => ValueOutcome::Proved { cases },
                ClaimForm::ScalarOperation if checked_cases == 0 => ValueOutcome::Vacuous,
                ClaimForm::ScalarOperation => ValueOutcome::Proved { cases },
            });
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
        let stop = Stop::Cancelled(CancelCause::Deadline);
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
