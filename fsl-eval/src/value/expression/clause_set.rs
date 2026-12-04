// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-107 "Clause sets": the state clauses of one invocation, one object or
//! one state evaluated together, and their combined outcome (FR-120).

use filament_eval::FamilyOutcome;
use filament_semantic_value::call::InputRefusal;
use fsl_semantics::model::clause_observation::Observation;
use fsl_semantics::model::observation::AdmittedObservations;
use ix_trace_rs::implements;
use std::collections::BTreeSet;

use filament_exact::{Meter, Outcome, ScalarLimits, Value};

use super::{resolve_clause, CheckedPackageEvaluation, ClauseEvaluation, QualifiedName};
use filament_eval::CallFailure;
use fsl_package::CheckedPackage;

/// One clause a set evaluated.
#[derive(Debug)]
pub struct ClauseSetEntry<E = ClauseEvaluation> {
    /// The clause's name.
    pub name: QualifiedName,
    /// The clause's evaluation.
    pub evaluation: E,
}

/// The conjunction of a clause set's entries (FR-120).
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum ClauseSetOutcome {
    /// Every entry is `Completed(true)`, or the set is empty.
    True,
    /// An entry is `Completed(false)`.
    False,
    /// No entry is `Completed(false)` and one or more completed no Boolean.
    Undecided,
    /// A clause evaluated to `Incomplete`; it is the last entry.
    Incomplete,
}

/// The results of a clause set, together.
#[derive(Debug)]
pub struct ClauseSetEvaluation<E = ClauseEvaluation> {
    /// One entry for each clause the set evaluated, in evaluation order.
    pub results: Vec<ClauseSetEntry<E>>,
    /// The entries combined.
    pub outcome: ClauseSetOutcome,
}

/// How one clause's evaluation counts toward its set's outcome.
/// What a clause set reads of the package it evaluates over (FR-107 "Clause
/// sets"): each named clause's observation, which groups it, and its
/// evaluation. The source route resolves the name in its checked graph;
/// the package route reads the clause node the observations were admitted
/// for (FR-940).
pub(crate) trait ClauseHost<O = fsl_semantics::model::observation::Observation> {
    type Evaluation;

    fn verdict(&self, evaluation: &Self::Evaluation) -> Verdict;

    /// A physical native failure stops the original group before another body.
    fn allocation_failed(&self, evaluation: &Self::Evaluation) -> bool;

    /// The ordinary owner retains its existing allocations. A diagnostic host
    /// admits its actual temporary slots before the same recipe grows them.
    fn before_push<T>(&self, _values: &mut Vec<T>) -> Result<(), CallFailure> {
        Ok(())
    }

    /// Reserve only physical capacity before the body. No result slot is
    /// initialized until its actual native evaluation is ready to move.
    fn prepare_result_capacity<T>(&self, _values: &mut Vec<T>) -> Result<(), CallFailure> {
        Ok(())
    }

    /// Lend the actual ready evaluation to its owner while admitting its
    /// destination slot. A diagnostic owner preserves an earlier native stop
    /// if this later metadata operation refuses; ordinary hosts keep their
    /// existing error policy.
    fn before_result_push<T>(
        &self,
        values: &mut Vec<T>,
        evaluation: Self::Evaluation,
    ) -> Result<Self::Evaluation, CallFailure> {
        self.before_push(values)?;
        Ok(evaluation)
    }

    /// An already produced undecided result keeps its original owner while
    /// later native row preparation runs. Ordinary hosts have no such loan.
    fn with_prior_results<T>(
        &self,
        results: &mut Vec<ClauseSetEntry<Self::Evaluation>>,
        _index: usize,
        run: &mut dyn FnMut(&mut Vec<ClauseSetEntry<Self::Evaluation>>) -> Result<T, CallFailure>,
    ) -> Result<T, CallFailure> {
        run(results)
    }

    /// A diagnostic host may produce the actual owned result name before the
    /// native body. The runner reserves only result/verdict CAPACITY before
    /// evaluation when this returns Some. Ordinary hosts retain the existing
    /// post-body clone and allocation order through the default None.
    #[implements("FR-226-AC-13")]
    fn prepare_name(&self, _name: &QualifiedName) -> Result<Option<QualifiedName>, CallFailure> {
        Ok(None)
    }

    fn clone_name(&self, name: &QualifiedName) -> Result<QualifiedName, CallFailure> {
        Ok(name.clone())
    }

    fn check_distinct(
        &self,
        clauses: &[(QualifiedName, &AdmittedObservations<O>)],
    ) -> Result<(), CallFailure> {
        let mut named = BTreeSet::new();
        for (name, _) in clauses {
            if !named.insert(name) {
                return Err(InputRefusal::DuplicateClause(name.to_string()).into());
            }
        }
        Ok(())
    }

    fn sort_group(
        &self,
        group: &mut [(&QualifiedName, &AdmittedObservations<O>)],
    ) -> Result<(), CallFailure> {
        group.sort_by(|left, right| left.0.cmp(right.0));
        Ok(())
    }

    /// The observation the clause's reads take, refusing as
    /// [`CheckedPackageEvaluation::evaluate_clause`] does.
    fn clause_observation(
        &self,
        name: &QualifiedName,
        observations: &AdmittedObservations<O>,
    ) -> Result<Observation, CallFailure>;

    /// Invoke the same clause under its owning meter policy. Ordinary hosts
    /// materialize the supplied meter here; a diagnostic host lends its actual
    /// request invocation inside its already funded native-frame callback.
    fn clause_using(
        &self,
        name: &QualifiedName,
        observations: &AdmittedObservations<O>,
        types: &filament_semantic_value::declaration::TypeEnvironment,
        fresh_meter: &mut dyn FnMut() -> Meter,
    ) -> Result<Self::Evaluation, CallFailure> {
        self.clause(name, observations, types, &mut fresh_meter())
    }

    /// The clause's evaluation.
    fn clause(
        &self,
        name: &QualifiedName,
        observations: &AdmittedObservations<O>,
        types: &filament_semantic_value::declaration::TypeEnvironment,
        meter: &mut Meter,
    ) -> Result<Self::Evaluation, CallFailure>;
}

impl ClauseHost for CheckedPackage {
    type Evaluation = ClauseEvaluation;
    fn verdict(&self, evaluation: &Self::Evaluation) -> Verdict {
        verdict(evaluation)
    }

    #[implements("FR-262-AC-14", "FR-1040-AC-13")]
    fn allocation_failed(&self, evaluation: &Self::Evaluation) -> bool {
        allocation_failed(evaluation)
    }

    fn clause_observation(
        &self,
        name: &QualifiedName,
        observations: &AdmittedObservations,
    ) -> Result<Observation, CallFailure> {
        Ok(resolve_clause(self, name, observations)?.observation())
    }

    fn clause(
        &self,
        name: &QualifiedName,
        observations: &AdmittedObservations,
        _types: &filament_semantic_value::declaration::TypeEnvironment,
        meter: &mut Meter,
    ) -> Result<ClauseEvaluation, CallFailure> {
        self.evaluate_clause(name, observations, meter)
    }
}

#[derive(Clone, Copy, Eq, PartialEq)]
pub(crate) enum Verdict {
    True,
    False,
    Undecided,
    Incomplete,
}

pub(super) fn verdict(evaluation: &ClauseEvaluation) -> Verdict {
    let outcome = &evaluation.evaluation.outcome;
    if matches!(
        outcome,
        FamilyOutcome::Evaluated(Outcome::Completed(Value::Boolean(true)))
    ) {
        Verdict::True
    } else if matches!(
        outcome,
        FamilyOutcome::Evaluated(Outcome::Completed(Value::Boolean(false)))
    ) {
        Verdict::False
    } else if matches!(outcome, FamilyOutcome::Evaluated(Outcome::Incomplete(_))) {
        Verdict::Incomplete
    } else {
        Verdict::Undecided
    }
}

#[implements("FR-262-AC-14", "FR-1040-AC-13")]
pub(super) fn allocation_failed(evaluation: &ClauseEvaluation) -> bool {
    matches!(
        &evaluation.evaluation.outcome,
        FamilyOutcome::FamilyEvaluated(filament_eval::FamilyResult::Refused(cause))
            if cause.catalog_code() == fsl_foundation::diagnostic::ALLOCATION_FAILED
    )
}

/// Evaluate `group` in order, each clause with a fresh meter; `false` when
/// the group stopped: on an `Incomplete` clause, or, with `short_circuit`,
/// on the first clause that is not `Completed(true)` (FR-006's
/// short-circuit, FSpec FR-151-AC-19). The clauses after the stop are
/// neither evaluated nor charged.
#[implements("FR-107-AC-18", "FR-226-AC-13")]
fn run_group<H: ClauseHost<O> + ?Sized, O>(
    package: &H,
    group: &[(&QualifiedName, &AdmittedObservations<O>)],
    types: &filament_semantic_value::declaration::TypeEnvironment,
    fresh_meter: &mut dyn FnMut() -> Meter,
    short_circuit: bool,
    results: &mut Vec<ClauseSetEntry<H::Evaluation>>,
    seen: &mut Vec<Verdict>,
) -> Result<bool, CallFailure> {
    // These are positions/outcomes of the ORIGINAL parallel native vectors,
    // not identities or admission receipts. No cause is cloned or reclassified.
    let mut false_seen = seen.contains(&Verdict::False);
    let mut prior = if false_seen {
        None
    } else {
        seen.iter()
            .position(|verdict| *verdict == Verdict::Undecided)
    };
    for (name, observations) in group {
        let mut evaluate = |results: &mut Vec<ClauseSetEntry<H::Evaluation>>| {
            let prepared_name = match package.prepare_name(name)? {
                Some(prepared_name) => {
                    package.prepare_result_capacity(results)?;
                    package.prepare_result_capacity(seen)?;
                    Some(prepared_name)
                }
                None => None,
            };
            let evaluation = package.clause_using(name, observations, types, fresh_meter)?;
            let verdict = package.verdict(&evaluation);
            Ok((prepared_name, evaluation, verdict))
        };
        let (prepared_name, evaluation, verdict) = match prior {
            Some(index) => package.with_prior_results(results, index, &mut evaluate)?,
            None => evaluate(results)?,
        };
        let allocation_failed = package.allocation_failed(&evaluation);
        let mut ready = Some((prepared_name, evaluation));
        let mut store = |results: &mut Vec<ClauseSetEntry<H::Evaluation>>| {
            let (prepared_name, evaluation) = ready.take().expect("one original ready result");
            match prepared_name {
                Some(name) => {
                    let evaluation = package.before_result_push(results, evaluation)?;
                    results.push(ClauseSetEntry { name, evaluation });
                    // The result slot was actually initialized before the next
                    // fallible admission. Temporarily move its ready value while
                    // the same owner protects that native cause for `seen`.
                    let ClauseSetEntry { name, evaluation } = results.pop().expect("just pushed");
                    let evaluation = package.before_result_push(seen, evaluation)?;
                    results.push(ClauseSetEntry { name, evaluation });
                    seen.push(verdict);
                }
                None => {
                    package.before_push(results)?;
                    let name = package.clone_name(name)?;
                    results.push(ClauseSetEntry { name, evaluation });
                    package.before_push(seen)?;
                    seen.push(verdict);
                }
            }
            Ok(())
        };
        // These actual native outcomes dominate an earlier undecided clause
        // under the ORIGINAL conjunction policy. Other rows retain the first
        // undecided owner during later ready-slot admission as well.
        if verdict == Verdict::False || verdict == Verdict::Incomplete || prior.is_none() {
            store(results)?;
        } else {
            package.with_prior_results(
                results,
                prior.expect("actual earlier undecided row"),
                &mut store,
            )?;
        }
        match verdict {
            Verdict::False => {
                false_seen = true;
                prior = None;
            }
            Verdict::Undecided if !false_seen && prior.is_none() => {
                prior = Some(results.len() - 1);
            }
            Verdict::True | Verdict::Incomplete | Verdict::Undecided => {}
        }
        if allocation_failed
            || verdict == Verdict::Incomplete
            || (short_circuit && verdict != Verdict::True)
        {
            return Ok(false);
        }
    }
    Ok(true)
}

/// FR-107 "Clause sets": the set's outcome from its entries' verdicts.
fn combine(verdicts: &[Verdict]) -> ClauseSetOutcome {
    if verdicts.contains(&Verdict::Incomplete) {
        ClauseSetOutcome::Incomplete
    } else if verdicts.contains(&Verdict::False) {
        ClauseSetOutcome::False
    } else if verdicts.contains(&Verdict::Undecided) {
        ClauseSetOutcome::Undecided
    } else {
        ClauseSetOutcome::True
    }
}

pub(super) fn evaluate<H: ClauseHost<O> + ?Sized, O>(
    package: &H,
    clauses: &[(QualifiedName, &AdmittedObservations<O>)],
    limits: ScalarLimits,
    types: &filament_semantic_value::declaration::TypeEnvironment,
) -> Result<ClauseSetEvaluation<H::Evaluation>, CallFailure> {
    evaluate_with_cancel(package, clauses, limits, types, None)
}

pub(crate) fn evaluate_with_cancel<H: ClauseHost<O> + ?Sized, O>(
    package: &H,
    clauses: &[(QualifiedName, &AdmittedObservations<O>)],
    limits: ScalarLimits,
    types: &filament_semantic_value::declaration::TypeEnvironment,
    cancel: Option<&filament_exact::Cancel>,
) -> Result<ClauseSetEvaluation<H::Evaluation>, CallFailure> {
    evaluate_with_meter_factory(package, clauses, types, &mut || {
        let meter = Meter::new(limits);
        match cancel {
            Some(cancel) => meter.with_cancel(cancel.clone()),
            None => meter,
        }
    })
}

/// Evaluate the same canonical clause groups using fresh ordinary meters
/// supplied by the owning run. Only their upstream work scope may be shared.
pub(crate) fn evaluate_with_meter_factory<H: ClauseHost<O> + ?Sized, O>(
    package: &H,
    clauses: &[(QualifiedName, &AdmittedObservations<O>)],
    types: &filament_semantic_value::declaration::TypeEnvironment,
    fresh_meter: &mut dyn FnMut() -> Meter,
) -> Result<ClauseSetEvaluation<H::Evaluation>, CallFailure> {
    // Refuse a bad set whole, before any clause is evaluated.
    package.check_distinct(clauses)?;
    let mut invariants = Vec::new();
    let mut preconditions = Vec::new();
    let mut postconditions = Vec::new();
    for (name, observations) in clauses {
        let group = match package.clause_observation(name, observations)? {
            Observation::Current => &mut invariants,
            Observation::Pre => &mut preconditions,
            Observation::Post => &mut postconditions,
        };
        package.before_push(group)?;
        group.push((name, *observations));
    }
    for group in [&mut invariants, &mut preconditions, &mut postconditions] {
        package.sort_group(group)?;
    }

    let mut results = Vec::new();
    let mut seen = Vec::new();
    let mut run = |group: &[(&QualifiedName, &AdmittedObservations<O>)], short_circuit: bool| {
        run_group(
            package,
            group,
            types,
            fresh_meter,
            short_circuit,
            &mut results,
            &mut seen,
        )
    };
    // Invariants never skip the clauses after them. Preconditions are a
    // conjunction under FR-006's short-circuit: the first one that is not
    // true ends the set, and postconditions follow only when every
    // precondition was evaluated and is true.
    if run(&invariants, false)? && run(&preconditions, true)? {
        run(&postconditions, false)?;
    }
    let outcome = combine(&seen);
    Ok(ClauseSetEvaluation { results, outcome })
}

#[cfg(test)]
mod tests {
    use super::{combine, ClauseSetOutcome, Verdict};

    /// FR-107 "Clause sets": `outcome` is `Incomplete` over everything,
    /// `False` over `Undecided`, `Undecided` over `True`, and `True` for an
    /// empty set. The `Undecided` entries are given here directly
    /// (TC-1039 step 6's clause does not check).
    #[test]
    fn the_outcome_combines_verdicts_by_precedence() {
        use Verdict::{False, Incomplete, True, Undecided};
        assert_eq!(combine(&[]), ClauseSetOutcome::True);
        assert_eq!(combine(&[True, True]), ClauseSetOutcome::True);
        assert_eq!(combine(&[True, Undecided]), ClauseSetOutcome::Undecided);
        assert_eq!(combine(&[Undecided, False]), ClauseSetOutcome::False);
        assert_eq!(combine(&[False, Incomplete]), ClauseSetOutcome::Incomplete);
    }
}

#[cfg(test)]
mod preparation_tests;
