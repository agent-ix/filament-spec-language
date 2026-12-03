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
pub struct ClauseSetEntry {
    /// The clause's name.
    pub name: QualifiedName,
    /// The clause's evaluation.
    pub evaluation: ClauseEvaluation,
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
    /// [`CheckedPackageEvaluation::evaluate_clause`] does.
    fn clause_observation(
        &self,
        name: &QualifiedName,
        observations: &AdmittedObservations,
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
enum Verdict {
    True,
    False,
    Undecided,
    Incomplete,
}

fn verdict(evaluation: &ClauseEvaluation) -> Verdict {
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

/// Evaluate `group` in order, each clause with a fresh meter; `false` when
/// the group stopped: on an `Incomplete` clause, or, with `short_circuit`,
/// on the first clause that is not `Completed(true)` (FR-006's
/// short-circuit, FSpec FR-151-AC-19). The clauses after the stop are
/// neither evaluated nor charged.
fn run_group<H: ClauseHost + ?Sized>(
    package: &H,
    group: &[(&QualifiedName, &AdmittedObservations)],
    types: &filament_semantic_value::declaration::TypeEnvironment,
    fresh_meter: &mut dyn FnMut() -> Meter,
    short_circuit: bool,
    results: &mut Vec<ClauseSetEntry>,
    seen: &mut Vec<Verdict>,
) -> Result<bool, CallFailure> {
    for (name, observations) in group {
        let mut meter = fresh_meter();
        let evaluation = package.clause(name, observations, types, &mut meter)?;
        let allocation_failed = matches!(
            &evaluation.evaluation.outcome,
            FamilyOutcome::FamilyEvaluated(filament_eval::FamilyResult::Refused(cause))
                if cause.catalog_code() == fsl_foundation::diagnostic::ALLOCATION_FAILED
        );
        let verdict = verdict(&evaluation);
        results.push(ClauseSetEntry {
            name: (*name).clone(),
            evaluation,
        });
        seen.push(verdict);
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

/// Evaluate the same canonical clause groups using fresh ordinary meters
/// supplied by the owning run. Only their upstream work scope may be shared.
#[implements("FR-107-AC-15", "FR-107-AC-16", "FR-107-AC-18", "FR-107-AC-19")]
pub(crate) fn evaluate_with_meter_factory<H: ClauseHost + ?Sized>(
    package: &H,
    clauses: &[(QualifiedName, &AdmittedObservations)],
    types: &filament_semantic_value::declaration::TypeEnvironment,
    fresh_meter: &mut dyn FnMut() -> Meter,
) -> Result<ClauseSetEvaluation, CallFailure> {
    if let [(name, observations)] = clauses {
        let observation = package.clause_observation(name, observations)?;
        let group = [(name, *observations)];
        let mut results = Vec::new();
        let mut seen = Vec::new();
        run_group(
            package,
            &group,
            types,
            fresh_meter,
            matches!(observation, Observation::Pre),
            &mut results,
            &mut seen,
        )?;
        return Ok(ClauseSetEvaluation {
            outcome: combine(&seen),
            results,
        });
    }
    // Refuse a bad set whole, before any clause is evaluated.
    let mut named = BTreeSet::new();
    for (name, _) in clauses {
        if !named.insert(name) {
            return Err(InputRefusal::DuplicateClause(name.to_string()).into());
        }
    }
    let mut invariants = Vec::new();
    let mut preconditions = Vec::new();
    let mut postconditions = Vec::new();
    for (name, observations) in clauses {
        let group = match package.clause_observation(name, observations)? {
            Observation::Current => &mut invariants,
            Observation::Pre => &mut preconditions,
            Observation::Post => &mut postconditions,
        };
        group.push((name, *observations));
    }
    for group in [&mut invariants, &mut preconditions, &mut postconditions] {
        group.sort_by(|left, right| left.0.cmp(right.0));
    }

    let mut results = Vec::new();
    let mut seen = Vec::new();
    let mut run = |group: &[(&QualifiedName, &AdmittedObservations)], short_circuit: bool| {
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
