// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-107 "Clause sets": the state clauses of one invocation, one object or
//! one state evaluated together, and their combined outcome (FR-120).

use filament_checked::model::observation::Observation;
use filament_eval::FamilyOutcome;
use filament_semantic_value::call::InputRefusal;
use fsl_semantics::model::observation::AdmittedObservations;
use std::collections::BTreeSet;

use filament_exact::{Meter, Outcome, ScalarLimits, Value};
use ix_trace_rs::implements;

use super::{resolve_clause, ClauseEvaluation, QualifiedName};
use filament_eval::CallFailure;
use fsl_package_base::CheckedPackage;

type EntryRunner<'a, Entry, T> = &'a mut dyn FnMut(&mut Vec<Entry>) -> Result<T, CallFailure>;

/// One clause a set evaluated.
#[derive(Debug)]
pub struct ClauseSetEntry {
    /// The clause's name.
    pub name: QualifiedName,
    /// The clause's evaluation.
    pub evaluation: ClauseEvaluation,
    /// The live owner used to fund semantic result projection.
    pub meter: Meter,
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
pub struct ClauseSetEvaluation {
    /// One entry for each clause the set evaluated, in evaluation order.
    pub results: Vec<ClauseSetEntry>,
    /// The entries combined.
    pub outcome: ClauseSetOutcome,
}

/// How one clause's evaluation counts toward its set's outcome.
/// What a clause set reads of the package it evaluates over (FR-107 "Clause
/// sets"): each named clause's observation, which groups it, and its
/// evaluation. The source route resolves the name in its checked graph;
/// the package route reads the clause node the observations were admitted
/// for (FR-940).
pub(crate) trait ClauseHost {
    /// The observation the clause's reads take, refusing as
    /// [`super::CheckedPackageEvaluation::evaluate_clause`] does.
    fn clause_observation(
        &self,
        name: &QualifiedName,
        observations: &AdmittedObservations,
        types: &filament_semantic_value::declaration::TypeEnvironment,
    ) -> Result<Observation, CallFailure>;

    /// The clause's evaluation.
    fn clause(
        &self,
        name: &QualifiedName,
        observations: &AdmittedObservations,
        types: &filament_semantic_value::declaration::TypeEnvironment,
        meter: &mut Meter,
    ) -> Result<ClauseEvaluation, CallFailure>;
}

impl ClauseHost for CheckedPackage {
    fn clause_observation(
        &self,
        name: &QualifiedName,
        observations: &AdmittedObservations,
        _types: &filament_semantic_value::declaration::TypeEnvironment,
    ) -> Result<Observation, CallFailure> {
        Ok(resolve_clause(self, name, observations)?.observation())
    }

    #[implements("FR-940-AC-78")]
    fn clause(
        &self,
        name: &QualifiedName,
        observations: &AdmittedObservations,
        types: &filament_semantic_value::declaration::TypeEnvironment,
        meter: &mut Meter,
    ) -> Result<ClauseEvaluation, CallFailure> {
        super::evaluate_source_clause_with_observation_using_allocation(
            self,
            name,
            observations,
            Some(types),
            meter,
            None,
            &mut fsl_foundation::native_allocation::NoQuotaReservation,
        )
    }
}

fn verdict(evaluation: &ClauseEvaluation) -> ClauseSetOutcome {
    let outcome = &evaluation.evaluation.outcome;
    if matches!(
        outcome,
        FamilyOutcome::Evaluated(Outcome::Completed(Value::Boolean(true)))
    ) {
        ClauseSetOutcome::True
    } else if matches!(
        outcome,
        FamilyOutcome::Evaluated(Outcome::Completed(Value::Boolean(false)))
    ) {
        ClauseSetOutcome::False
    } else if matches!(outcome, FamilyOutcome::Evaluated(Outcome::Incomplete(_))) {
        ClauseSetOutcome::Incomplete
    } else {
        ClauseSetOutcome::Undecided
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
/// Private clause-set execution and custody policy; the ordinary host stays unchanged.
pub(crate) trait ClauseSetPolicy {
    type Input;
    type Evaluation;
    type Entry;

    fn entry(&self, name: QualifiedName, evaluation: Self::Evaluation) -> Self::Entry;
    fn split_entry(&self, entry: Self::Entry) -> (QualifiedName, Self::Evaluation);
    fn allocation_failed(&self, evaluation: &Self::Evaluation) -> bool;

    fn verdict(&self, evaluation: &Self::Evaluation) -> ClauseSetOutcome;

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
    ///
    fn with_prior_results<T>(
        &self,
        results: &mut Vec<Self::Entry>,
        _index: usize,
        run: EntryRunner<'_, Self::Entry, T>,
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

    fn check_distinct(&self, clauses: &[(QualifiedName, &Self::Input)]) -> Result<(), CallFailure> {
        let mut named = BTreeSet::new();
        for (name, _) in clauses {
            if !named.insert(name) {
                return Err(InputRefusal::DuplicateClause(name.render_double_colon()).into());
            }
        }
        Ok(())
    }

    fn sort_group(&self, group: &mut [(&QualifiedName, &Self::Input)]) -> Result<(), CallFailure> {
        group.sort_by(|left, right| left.0.cmp(right.0));
        Ok(())
    }

    /// The observation the clause's reads take, refusing as
    /// [`super::CheckedPackageEvaluation::evaluate_clause`] does.
    fn clause_observation(
        &self,
        name: &QualifiedName,
        observations: &Self::Input,
    ) -> Result<Observation, CallFailure>;

    /// Invoke the same clause under its owning meter policy. Ordinary hosts
    /// materialize the supplied meter here; a diagnostic host lends its actual
    /// request invocation inside its already funded native-frame callback.
    fn clause_using(
        &self,
        name: &QualifiedName,
        observations: &Self::Input,
        types: &filament_semantic_value::declaration::TypeEnvironment,
    ) -> Result<Self::Evaluation, CallFailure>;
}

struct Ordinary<'a, H: ?Sized>(
    &'a H,
    &'a filament_semantic_value::declaration::TypeEnvironment,
    std::cell::RefCell<&'a mut dyn FnMut() -> Meter>,
);
impl<H: ClauseHost + ?Sized> ClauseSetPolicy for Ordinary<'_, H> {
    type Input = AdmittedObservations;
    type Evaluation = (ClauseEvaluation, Meter);
    type Entry = ClauseSetEntry;
    fn entry(&self, name: QualifiedName, (evaluation, meter): Self::Evaluation) -> Self::Entry {
        ClauseSetEntry {
            name,
            evaluation,
            meter,
        }
    }
    fn split_entry(&self, entry: Self::Entry) -> (QualifiedName, Self::Evaluation) {
        (entry.name, (entry.evaluation, entry.meter))
    }
    fn verdict(&self, evaluation: &Self::Evaluation) -> ClauseSetOutcome {
        verdict(&evaluation.0)
    }
    fn allocation_failed(&self, evaluation: &Self::Evaluation) -> bool {
        allocation_failed(&evaluation.0)
    }
    #[implements("FR-940-AC-78")]
    fn clause_observation(
        &self,
        name: &QualifiedName,
        observations: &Self::Input,
    ) -> Result<Observation, CallFailure> {
        self.0.clause_observation(name, observations, self.1)
    }
    fn clause_using(
        &self,
        name: &QualifiedName,
        observations: &Self::Input,
        types: &filament_semantic_value::declaration::TypeEnvironment,
    ) -> Result<Self::Evaluation, CallFailure> {
        let mut meter = (self.2.borrow_mut())();
        let evaluation = self.0.clause(name, observations, types, &mut meter)?;
        Ok((evaluation, meter))
    }
}

type PlanMeterLoan<'a> = dyn FnMut(
    &mut dyn FnMut(&mut Meter) -> Result<ClauseEvaluation, CallFailure>,
) -> Result<ClauseEvaluation, CallFailure> + 'a;

struct PlanClauses<'a, H: ?Sized> {
    package: &'a H,
    types: &'a filament_semantic_value::declaration::TypeEnvironment,
    loan: std::cell::RefCell<&'a mut PlanMeterLoan<'a>>,
}

impl<H: ClauseHost + ?Sized> ClauseSetPolicy for PlanClauses<'_, H> {
    type Input = AdmittedObservations;
    type Evaluation = ClauseEvaluation;
    type Entry = (QualifiedName, ClauseEvaluation);

    fn entry(&self, name: QualifiedName, evaluation: Self::Evaluation) -> Self::Entry {
        (name, evaluation)
    }

    fn split_entry(&self, entry: Self::Entry) -> (QualifiedName, Self::Evaluation) {
        entry
    }

    fn verdict(&self, evaluation: &Self::Evaluation) -> ClauseSetOutcome {
        verdict(evaluation)
    }

    fn allocation_failed(&self, evaluation: &Self::Evaluation) -> bool {
        allocation_failed(evaluation)
    }

    fn clause_observation(
        &self,
        name: &QualifiedName,
        observations: &Self::Input,
    ) -> Result<Observation, CallFailure> {
        self.package.clause_observation(name, observations, self.types)
    }

    #[implements("FR-940-AC-78", "FR-1012-AC-19")]
    fn clause_using(
        &self,
        name: &QualifiedName,
        observations: &Self::Input,
        types: &filament_semantic_value::declaration::TypeEnvironment,
    ) -> Result<Self::Evaluation, CallFailure> {
        (self.loan.borrow_mut())(&mut |meter| {
            self.package.clause(name, observations, types, meter)
        })
    }
}

pub(crate) struct PolicyEvaluation<E> {
    pub(crate) results: Vec<E>,
    pub(crate) outcome: ClauseSetOutcome,
}

/// Evaluate `group` in order, each clause with a fresh meter; `false` when
/// the group stopped: on an `Incomplete` clause, or, with `short_circuit`,
/// on the first clause that is not `Completed(true)` (FR-006's
/// short-circuit, FSpec FR-151-AC-19). The clauses after the stop are
/// neither evaluated nor charged.
#[implements("FR-107-AC-18", "FR-226-AC-13")]
fn run_group<H: ClauseSetPolicy + ?Sized>(
    package: &H,
    group: &[(&QualifiedName, &H::Input)],
    types: &filament_semantic_value::declaration::TypeEnvironment,
    short_circuit: bool,
    results: &mut Vec<H::Entry>,
    seen: &mut Vec<ClauseSetOutcome>,
) -> Result<bool, CallFailure> {
    // These are positions/outcomes of the ORIGINAL parallel native vectors,
    // not identities or admission receipts. No cause is cloned or reclassified.
    let mut false_seen = seen.contains(&ClauseSetOutcome::False);
    let mut prior = if false_seen {
        None
    } else {
        seen.iter()
            .position(|verdict| *verdict == ClauseSetOutcome::Undecided)
    };
    for (name, observations) in group {
        let mut evaluate = |results: &mut Vec<H::Entry>| {
            let prepared_name = match package.prepare_name(name)? {
                Some(prepared_name) => {
                    package.prepare_result_capacity(results)?;
                    package.prepare_result_capacity(seen)?;
                    Some(prepared_name)
                }
                None => None,
            };
            let evaluation = package.clause_using(name, observations, types)?;
            let verdict = package.verdict(&evaluation);
            let allocation_failed = package.allocation_failed(&evaluation);
            Ok((prepared_name, evaluation, verdict, allocation_failed))
        };
        let (prepared_name, evaluation, verdict, allocation_failed) = match prior {
            Some(index) => package.with_prior_results(results, index, &mut evaluate)?,
            None => evaluate(results)?,
        };
        let mut ready = Some((prepared_name, evaluation));
        let mut store = |results: &mut Vec<H::Entry>| {
            let (prepared_name, evaluation) = ready.take().expect("one original ready result");
            match prepared_name {
                Some(name) => {
                    let evaluation = package.before_result_push(results, evaluation)?;
                    results.push(package.entry(name, evaluation));
                    // The result slot was actually initialized before the next
                    // fallible admission. Temporarily move its ready value while
                    // the same owner protects that native cause for `seen`.
                    let (name, evaluation) =
                        package.split_entry(results.pop().expect("just pushed"));
                    let evaluation = package.before_result_push(seen, evaluation)?;
                    results.push(package.entry(name, evaluation));
                    seen.push(verdict);
                }
                None => {
                    package.before_push(results)?;
                    let name = package.clone_name(name)?;
                    results.push(package.entry(name, evaluation));
                    package.before_push(seen)?;
                    seen.push(verdict);
                }
            }
            Ok(())
        };
        // These actual native outcomes dominate an earlier undecided clause
        // under the ORIGINAL conjunction policy. Other rows retain the first
        // undecided owner during later ready-slot admission as well.
        let dominates =
            verdict == ClauseSetOutcome::False || verdict == ClauseSetOutcome::Incomplete;
        if let Some(prior) = prior.filter(|_| !dominates) {
            package.with_prior_results(results, prior, &mut store)?;
        } else {
            store(results)?;
        }
        match verdict {
            ClauseSetOutcome::False => {
                false_seen = true;
                prior = None;
            }
            ClauseSetOutcome::Undecided if !false_seen && prior.is_none() => {
                prior = Some(results.len() - 1);
            }
            ClauseSetOutcome::True | ClauseSetOutcome::Incomplete | ClauseSetOutcome::Undecided => {
            }
        }
        if allocation_failed
            || verdict == ClauseSetOutcome::Incomplete
            || (short_circuit && verdict != ClauseSetOutcome::True)
        {
            return Ok(false);
        }
    }
    Ok(true)
}

/// FR-107 "Clause sets": the set's outcome from its entries' verdicts.
fn combine(verdicts: &[ClauseSetOutcome]) -> ClauseSetOutcome {
    if verdicts.contains(&ClauseSetOutcome::Incomplete) {
        ClauseSetOutcome::Incomplete
    } else if verdicts.contains(&ClauseSetOutcome::False) {
        ClauseSetOutcome::False
    } else if verdicts.contains(&ClauseSetOutcome::Undecided) {
        ClauseSetOutcome::Undecided
    } else {
        ClauseSetOutcome::True
    }
}

pub(super) fn evaluate<H: ClauseHost + ?Sized>(
    package: &H,
    clauses: &[(QualifiedName, &AdmittedObservations)],
    limits: ScalarLimits,
    types: &filament_semantic_value::declaration::TypeEnvironment,
) -> Result<ClauseSetEvaluation, CallFailure> {
    evaluate_with_cancel(package, clauses, limits, types, None)
}

pub(crate) fn evaluate_with_cancel<H: ClauseHost + ?Sized>(
    package: &H,
    clauses: &[(QualifiedName, &AdmittedObservations)],
    limits: ScalarLimits,
    types: &filament_semantic_value::declaration::TypeEnvironment,
    cancel: Option<&filament_exact::Cancel>,
) -> Result<ClauseSetEvaluation, CallFailure> {
    evaluate_with_meter_factory(package, clauses, types, &mut || {
        let meter = Meter::new(limits);
        match cancel {
            Some(cancel) => meter.with_cancel(cancel.clone()),
            None => meter,
        }
    })
}

#[implements("FR-940-AC-78")]
pub(crate) fn evaluate_with_meter_factory<H: ClauseHost + ?Sized>(
    package: &H,
    clauses: &[(QualifiedName, &AdmittedObservations)],
    types: &filament_semantic_value::declaration::TypeEnvironment,
    fresh_meter: &mut dyn FnMut() -> Meter,
) -> Result<ClauseSetEvaluation, CallFailure> {
    let owner = Ordinary(package, types, std::cell::RefCell::new(fresh_meter));
    let PolicyEvaluation { results, outcome } = evaluate_policy(&owner, clauses, types)?;
    Ok(ClauseSetEvaluation { results, outcome })
}

/// Run the original clause-set recipe with one native ledger loan per body.
#[implements("FR-107-AC-18", "FR-940-AC-78", "FR-1012-AC-19")]
pub(crate) fn evaluate_plan_clause_set<'a, H: ClauseHost + ?Sized>(
    package: &'a H,
    clauses: &[(QualifiedName, &AdmittedObservations)],
    types: &'a filament_semantic_value::declaration::TypeEnvironment,
    loan: &'a mut PlanMeterLoan<'a>,
) -> Result<PolicyEvaluation<(QualifiedName, ClauseEvaluation)>, CallFailure> {
    let owner = PlanClauses {
        package,
        types,
        loan: std::cell::RefCell::new(loan),
    };
    evaluate_policy(&owner, clauses, types)
}

#[implements("FR-107-AC-18", "FR-226-AC-13")]
pub(crate) fn evaluate_policy<H: ClauseSetPolicy + ?Sized>(
    package: &H,
    clauses: &[(QualifiedName, &H::Input)],
    types: &filament_semantic_value::declaration::TypeEnvironment,
) -> Result<PolicyEvaluation<H::Entry>, CallFailure> {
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
    let mut run = |group: &[(&QualifiedName, &H::Input)], short_circuit: bool| {
        run_group(
            package,
            group,
            types,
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
    Ok(PolicyEvaluation { results, outcome })
}

#[cfg(test)]
mod tests {
    use super::{combine, ClauseSetOutcome};
    use ix_trace_rs::trace;

    /// FR-107 "Clause sets": `outcome` is `Incomplete` over everything,
    /// `False` over `Undecided`, `Undecided` over `True`, and `True` for an
    /// empty set. The `Undecided` entries are given here directly
    /// (TC-1039 step 6's clause does not check).
    #[trace("FR-107-AC-18")]
    #[test]
    fn the_outcome_combines_verdicts_by_precedence() {
        use ClauseSetOutcome::{False, Incomplete, True, Undecided};
        assert_eq!(combine(&[]), ClauseSetOutcome::True);
        assert_eq!(combine(&[True, True]), ClauseSetOutcome::True);
        assert_eq!(combine(&[True, Undecided]), ClauseSetOutcome::Undecided);
        assert_eq!(combine(&[Undecided, False]), ClauseSetOutcome::False);
        assert_eq!(combine(&[False, Incomplete]), ClauseSetOutcome::Incomplete);
    }
}

#[cfg(test)]
mod preparation_tests;
