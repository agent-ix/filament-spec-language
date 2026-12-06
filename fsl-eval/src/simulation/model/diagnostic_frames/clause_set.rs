// SPDX-License-Identifier: AGPL-3.0-or-later
//! The original ClauseSet policy over funded, original native source frames.

use ix_trace_rs::implements;
use std::cell::RefCell;
use std::mem::size_of;

use filament_eval::CallFailure;
use filament_exact::Value;
use filament_semantic_value::call::InputRefusal;
use filament_semantic_value::catalog::InternalFault;
use fsl_foundation::budget::DiagnosticStop;
use fsl_foundation::diagnostic::DiagnosticEvaluation;
use fsl_semantics::model::clause_observation::Observation as ClauseObservation;
use fsl_semantics::model::object_environment::ReferenceOrigins;
use fsl_semantics::model::observation::{AdmittedObservations, Observation};
use fsl_semantics::source::CheckedStateClause;

use super::super::contracts::Conjunction;
use super::super::domain::values::Values;
use super::super::walk::{stop, Walk};
use super::super::{ClauseInfo, ModelKeyError, ModelKeyExpansionError, BROKEN};
use crate::simulation::ExpansionStop;
use crate::value::{ClauseSetOutcome, ClauseSetVerdict, QualifiedName};

type Original = DiagnosticEvaluation<ReferenceOrigins>;
struct Retained<'points> {
    original: Option<Original>,
    selection: Option<crate::value::PreparedDiagnosticSelection<'points, 'points>>,
}

struct NativeEntry<'points> {
    name: QualifiedName,
    evaluation: Retained<'points>,
}
impl<'points> Retained<'points> {
    fn original(&self) -> &Original {
        self.original
            .as_ref()
            .expect("the original result is outside a synchronous owner loan")
    }
    fn into_parts(
        self,
    ) -> (
        Original,
        crate::value::PreparedDiagnosticSelection<'points, 'points>,
    ) {
        (
            self.original.expect("original owned evaluation"),
            self.selection.expect("original owned point selection"),
        )
    }
}

enum Clauses<'prepared> {
    Source(&'prepared fsl_package::CheckedPackage),
    Package(super::super::walk::DiagnosticPackageClauses<'prepared>),
}

enum Resolved<'clause> {
    Source(&'clause CheckedStateClause),
    Package(&'clause crate::value::ProjectedClause),
}

impl Resolved<'_> {
    fn observation(&self) -> fsl_semantics::model::clause_observation::Observation {
        match self {
            Self::Source(clause) => clause.observation(),
            Self::Package(projected) => projected.clause.observation(),
        }
    }
}

struct Host<'walk, 'state, 'tree> {
    walk: &'walk Walk<'state, 'tree>,
    clauses: Clauses<'walk>,
    expansion: RefCell<Option<ExpansionStop>>,
}

impl<'walk, 'state, 'tree> Host<'walk, 'state, 'tree> {
    fn unwind(&self, original: ExpansionStop) -> CallFailure {
        self.expansion.borrow_mut().get_or_insert(original);
        // Private synchronous unwind only: conjunction retrieves the original
        // slot before inspecting this marker. It never becomes a native cause.
        CallFailure::Fault(InternalFault::new("FR-226", "native-clause-set-unwind"))
    }

    fn metadata<T>(
        &self,
        build: &mut impl FnMut(&mut Values<'_>) -> Result<T, ModelKeyExpansionError>,
    ) -> Result<T, CallFailure> {
        self.walk
            .prepare_native_values(build)
            .map_err(|original| self.unwind(original))
    }

    #[implements("FR-226-AC-13")]
    fn push_metadata<T>(&self, values: &mut Vec<T>, ready: T) -> Result<(), CallFailure> {
        let mut ready = Some(ready);
        self.metadata(&mut |owner| {
            let ready = ready
                .take()
                .ok_or_else(|| ModelKeyExpansionError::Expansion(stop(BROKEN)))?;
            let pushed = owner.push(values, ready);
            owner.required(pushed)
        })
    }

    fn name_work(&self, left: &QualifiedName, right: &QualifiedName) -> Result<(), CallFailure> {
        self.metadata(&mut |values| {
            for name in [left, right] {
                let visited = values.work(1);
                values.required(visited)?;
                for segment in name.segments() {
                    let work =
                        u64::try_from(segment.len()).map_err(|_| ModelKeyError::SizeOverflow)?;
                    let visited =
                        values.work(work.checked_add(1).ok_or(ModelKeyError::SizeOverflow)?);
                    values.required(visited)?;
                }
            }
            Ok(())
        })
    }

    fn text_work(&self, left: &str, right: &str) -> Result<(), CallFailure> {
        self.metadata(&mut |values| {
            let units = left
                .len()
                .checked_add(right.len())
                .and_then(|n| n.checked_add(1))
                .and_then(|n| u64::try_from(n).ok())
                .ok_or(ModelKeyError::SizeOverflow)?;
            let work = values.work(units);
            values.required(work)
        })
    }

    fn display_name(&self, name: &QualifiedName) -> Result<String, CallFailure> {
        self.metadata(&mut |values| {
            let separators = name
                .segments()
                .len()
                .saturating_sub(1)
                .checked_mul(2)
                .ok_or(ModelKeyError::SizeOverflow)?;
            let mut length = separators;
            for segment in name.segments() {
                length = length
                    .checked_add(segment.len())
                    .ok_or(ModelKeyError::SizeOverflow)?;
            }
            // Original QualifiedName Display creates its joined temporary,
            // then writes that exact spelling to the returned String.
            for _ in 0..2 {
                let retained = values.storage(length);
                values.required(retained)?;
                let work =
                    values.work(u64::try_from(length).map_err(|_| ModelKeyError::SizeOverflow)?);
                values.required(work)?;
            }
            Ok(name.to_string())
        })
    }

    #[implements("FR-226-AC-13", "FR-226-AC-16")]
    fn native_clause<O: std::borrow::Borrow<Observation>>(
        &self,
        name: &QualifiedName,
        observations: &AdmittedObservations<O>,
    ) -> Result<Retained<'state>, CallFailure> {
        let clause = self.resolve(name, observations)?;
        let evaluated = match clause {
            Resolved::Source(clause) => {
                let Clauses::Source(package) = &self.clauses else {
                    return Err(CallFailure::Fault(InternalFault::new(
                        "FR-226",
                        "a-native-source-clause-has-its-source-owner",
                    )));
                };
                self.walk
                    .state_clause_diagnostic(package, clause, observations)
            }
            Resolved::Package(projected) => self
                .walk
                .package_state_clause_diagnostic(projected, observations),
        };
        let original = evaluated
            .map_err(|original| self.unwind(original))?
            .map_err(CallFailure::Fault)?;
        let points = self.walk.diagnostic_points.ok_or_else(|| {
            CallFailure::Fault(InternalFault::new(
                "diagnostic-points",
                "a-native-clause-has-its-original-point-owner",
            ))
        })?;
        Ok(Retained {
            original: Some(original),
            selection: Some(points.take_selection()),
        })
    }

    fn resolve<O>(
        &self,
        name: &QualifiedName,
        observations: &AdmittedObservations<O>,
    ) -> Result<Resolved<'_>, CallFailure> {
        let Some(selected) = name.as_unqualified() else {
            return Err(InputRefusal::UnknownClause(self.display_name(name)?).into());
        };
        match &self.clauses {
            Clauses::Source(package) => {
                for clause in package.graph().state_clauses() {
                    self.text_work(selected, clause.name())?;
                    if clause.name() != selected {
                        continue;
                    }
                    let identical = self.metadata(&mut |values| {
                        values
                            .budget
                            .nodes_equal(clause.node(), &observations.clause)
                    })?;
                    if !identical {
                        return Err(InputRefusal::ObservationsMismatch.into());
                    }
                    return Ok(Resolved::Source(clause));
                }
                Err(InputRefusal::UnknownClause(self.display_name(name)?).into())
            }
            Clauses::Package((_, _, clauses)) => {
                for projected in *clauses {
                    let identical = self.metadata(&mut |values| {
                        values
                            .budget
                            .nodes_equal(&projected.declaration.identity, &observations.clause)
                    })?;
                    if !identical {
                        continue;
                    }
                    self.text_work(selected, &projected.declaration.name)?;
                    if selected != projected.declaration.name {
                        return Err(CallFailure::Fault(InternalFault::new(
                            "FR-226",
                            "a-native-clause-borrows-its-original-prepared-name",
                        )));
                    }
                    return Ok(Resolved::Package(projected));
                }
                Err(InputRefusal::ObservationsMismatch.into())
            }
        }
    }
}

impl<'walk, 'state, 'tree> Host<'walk, 'state, 'tree> {
    fn allocation_failed(&self, evaluation: &Retained<'state>) -> bool {
        match evaluation.original() {
            DiagnosticEvaluation::FamilyRefused { cause, .. } => {
                cause.catalog_code() == fsl_foundation::diagnostic::ALLOCATION_FAILED
            }
            DiagnosticEvaluation::Stopped {
                cause:
                    DiagnosticStop::Allocation { .. }
                    | DiagnosticStop::StorageAllocation(_)
                    | DiagnosticStop::IdentityCopy(filament_exact::IdentityCopyError::Allocation {
                        ..
                    }),
                ..
            } => true,
            DiagnosticEvaluation::Completed { .. }
            | DiagnosticEvaluation::Unavailable { .. }
            | DiagnosticEvaluation::Stopped { .. }
            | DiagnosticEvaluation::FamilyUndefined { .. }
            | DiagnosticEvaluation::FamilyIncomplete { .. } => false,
        }
    }

    fn verdict(&self, evaluation: &Retained<'state>) -> ClauseSetVerdict {
        match evaluation.original() {
            DiagnosticEvaluation::Completed {
                value: Value::Boolean(true),
                ..
            } => ClauseSetVerdict::True,
            DiagnosticEvaluation::Completed {
                value: Value::Boolean(false),
                ..
            } => ClauseSetVerdict::False,
            DiagnosticEvaluation::FamilyIncomplete { .. }
            | DiagnosticEvaluation::Stopped {
                cause: DiagnosticStop::KernelAccounting { .. } | DiagnosticStop::Budget(_),
                ..
            } => ClauseSetVerdict::Incomplete,
            DiagnosticEvaluation::Completed { .. }
            | DiagnosticEvaluation::Stopped { .. }
            | DiagnosticEvaluation::Unavailable { .. }
            | DiagnosticEvaluation::FamilyRefused { .. }
            | DiagnosticEvaluation::FamilyUndefined { .. } => ClauseSetVerdict::Undecided,
        }
    }

    #[implements("FR-226-AC-13")]
    fn before_push<T>(&self, values: &mut Vec<T>) -> Result<(), CallFailure> {
        self.metadata(&mut |owner| {
            let work = owner.work(1);
            owner.required(work)?;
            let admitted = owner.room(values, 1);
            owner.required(admitted)
        })
    }

    #[implements("FR-226-AC-13")]
    fn prepare_result_capacity<T>(&self, values: &mut Vec<T>) -> Result<(), CallFailure> {
        self.metadata(&mut |owner| {
            let permitted = owner.capacity_room(values, 1);
            owner.required(permitted)
        })
    }

    #[implements("FR-226-AC-13", "FR-226-AC-16")]
    fn before_result_push<T>(
        &self,
        values: &mut Vec<T>,
        evaluation: Retained<'state>,
    ) -> Result<Retained<'state>, CallFailure> {
        if matches!(
            evaluation.original(),
            DiagnosticEvaluation::Completed {
                value: Value::Boolean(_),
                ..
            }
        ) {
            self.before_push(values)?;
            return Ok(evaluation);
        }
        let retain = self.walk.diagnostic_clause_storage.ok_or_else(|| {
            CallFailure::Fault(InternalFault::new(
                "diagnostic-clause-storage",
                "a-native-clause-has-its-original-first-stop-owner",
            ))
        })?;
        let (original, selection) = evaluation.into_parts();
        match retain(original, &mut || self.before_push(values)) {
            Ok(original) => Ok(Retained {
                original: Some(original),
                selection: Some(selection),
            }),
            Err(original) => {
                self.walk.hold_diagnostic_selection(selection);
                self.walk
                    .restore_diagnostic_selection()
                    .map_err(|original| self.unwind(original))?;
                Err(original)
            }
        }
    }

    #[implements("FR-226-AC-13", "FR-226-AC-16")]
    fn with_current_result<T>(
        &self,
        evaluation: Retained<'state>,
        run: impl FnOnce() -> Result<T, CallFailure>,
    ) -> Result<(T, Retained<'state>), CallFailure> {
        if matches!(
            evaluation.original(),
            DiagnosticEvaluation::Completed {
                value: Value::Boolean(_),
                ..
            }
        ) {
            return run().map(|value| (value, evaluation));
        }
        let retain = self.walk.diagnostic_clause_storage.ok_or_else(|| {
            CallFailure::Fault(InternalFault::new(
                "diagnostic-clause-storage",
                "a-native-clause-keeps-its-original-during-name-projection",
            ))
        })?;
        let (original, selection) = evaluation.into_parts();
        let mut ready = None;
        let mut run = Some(run);
        match retain(original, &mut || {
            ready = Some(run
                .take()
                .expect("the original native name projection runs once")(
            )?);
            Ok(())
        }) {
            Ok(original) => Ok((
                ready.expect("the original native name projection completed"),
                Retained {
                    original: Some(original),
                    selection: Some(selection),
                },
            )),
            Err(original) => {
                self.walk.hold_diagnostic_selection(selection);
                self.walk
                    .restore_diagnostic_selection()
                    .map_err(|original| self.unwind(original))?;
                Err(original)
            }
        }
    }

    #[implements("FR-226-AC-13", "FR-226-AC-16")]
    fn with_prior_result<T>(
        &self,
        results: &mut Vec<NativeEntry<'state>>,
        index: usize,
        run: &mut dyn FnMut(&mut Vec<NativeEntry<'state>>) -> Result<T, CallFailure>,
    ) -> Result<T, CallFailure> {
        let valid = results.get(index).is_some_and(|entry| {
            !matches!(
                entry.evaluation.original(),
                DiagnosticEvaluation::Completed {
                    value: Value::Boolean(_),
                    ..
                }
            )
        });
        if !valid {
            return Err(CallFailure::Fault(InternalFault::new(
                "diagnostic-clause-storage",
                "the-original-undecided-row-has-its-owned-result",
            )));
        }
        let retain = self.walk.diagnostic_clause_storage.ok_or_else(|| {
            CallFailure::Fault(InternalFault::new(
                "diagnostic-clause-storage",
                "an-undecided-result-keeps-its-original-owner",
            ))
        })?;
        let original = results[index]
            .evaluation
            .original
            .take()
            .expect("actual earlier native result");
        let mut next = None;
        let result = retain(original, &mut || {
            next = Some(run(results)?);
            Ok(())
        });
        match result {
            Ok(original) => {
                results[index].evaluation.original = Some(original);
                Ok(next.expect("the original native row operation completed"))
            }
            Err(original) => {
                let selection = results[index]
                    .evaluation
                    .selection
                    .take()
                    .expect("earlier genuine native point");
                self.walk.hold_diagnostic_selection(selection);
                self.walk
                    .restore_diagnostic_selection()
                    .map_err(|original| self.unwind(original))?;
                Err(original)
            }
        }
    }

    #[implements("FR-226-AC-13")]
    fn clone_name(&self, name: &QualifiedName) -> Result<QualifiedName, CallFailure> {
        self.metadata(&mut |values| {
            let bytes = name
                .segments()
                .len()
                .checked_mul(size_of::<String>())
                .ok_or(ModelKeyError::SizeOverflow)?;
            let admitted = values.storage(bytes);
            values.required(admitted)?;
            for segment in name.segments() {
                let admitted = values.text_room(segment);
                values.required(admitted)?;
            }
            Ok(name.clone())
        })
    }

    #[implements("FR-226-AC-13")]
    fn check_distinct<O>(
        &self,
        clauses: &[(QualifiedName, &AdmittedObservations<O>)],
    ) -> Result<(), CallFailure> {
        for (index, (name, _)) in clauses.iter().enumerate() {
            for (previous, _) in &clauses[..index] {
                self.name_work(name, previous)?;
                if name == previous {
                    return Err(InputRefusal::DuplicateClause(self.display_name(name)?).into());
                }
            }
        }
        Ok(())
    }

    #[implements("FR-226-AC-13")]
    fn sort_group<'observations, O>(
        &self,
        group: &mut [(
            &'observations QualifiedName,
            &'observations AdmittedObservations<O>,
        )],
    ) -> Result<(), CallFailure> {
        for index in 1..group.len() {
            let mut at = index;
            while at > 0 {
                self.name_work(group[at - 1].0, group[at].0)?;
                if group[at - 1].0 <= group[at].0 {
                    break;
                }
                self.metadata(&mut |values| {
                    let work = values.work(1);
                    values.required(work)
                })?;
                group.swap(at - 1, at);
                at -= 1;
            }
        }
        Ok(())
    }

    #[implements("FR-226-AC-13")]
    fn clause_observation<O>(
        &self,
        name: &QualifiedName,
        observations: &AdmittedObservations<O>,
    ) -> Result<ClauseObservation, CallFailure> {
        Ok(self.resolve(name, observations)?.observation())
    }
}

#[implements("FR-226-AC-13", "FR-226-AC-16")]
fn with_prior_results<'state, T>(
    host: &Host<'_, 'state, '_>,
    results: &mut Vec<NativeEntry<'state>>,
    index: usize,
    run: &mut dyn FnMut(&mut Vec<NativeEntry<'state>>) -> Result<T, CallFailure>,
) -> Result<T, CallFailure> {
    if index >= results.len() {
        return run(results);
    }
    let completed_boolean = matches!(
        results[index].evaluation.original(),
        DiagnosticEvaluation::Completed {
            value: Value::Boolean(_),
            ..
        }
    );
    if completed_boolean {
        return with_prior_results(host, results, index + 1, run);
    }
    host.with_prior_result(results, index, &mut |results| {
        with_prior_results(host, results, index + 1, run)
    })
}

#[derive(Default)]
struct NativeOutcome {
    incomplete: bool,
    false_value: bool,
    undecided: bool,
}
impl NativeOutcome {
    #[implements("FR-107-AC-18")]
    fn observe(&mut self, verdict: ClauseSetVerdict) {
        match verdict {
            ClauseSetVerdict::True => {}
            ClauseSetVerdict::False => self.false_value = true,
            ClauseSetVerdict::Undecided => self.undecided = true,
            ClauseSetVerdict::Incomplete => self.incomplete = true,
        }
    }

    #[implements("FR-107-AC-18")]
    fn finish(&self) -> ClauseSetOutcome {
        if self.incomplete {
            ClauseSetOutcome::Incomplete
        } else if self.false_value {
            ClauseSetOutcome::False
        } else if self.undecided {
            ClauseSetOutcome::Undecided
        } else {
            ClauseSetOutcome::True
        }
    }
}

#[implements("FR-107-AC-18", "FR-226-AC-13", "FR-226-AC-16")]
fn run_native_group<'state, O: std::borrow::Borrow<Observation>>(
    host: &Host<'_, 'state, '_>,
    group: &[(&QualifiedName, &AdmittedObservations<O>)],
    short_circuit: bool,
    results: &mut Vec<NativeEntry<'state>>,
    outcome: &mut NativeOutcome,
) -> Result<bool, CallFailure> {
    for (name, observations) in group {
        let mut entry = None;
        let mut current = |results: &mut Vec<NativeEntry<'state>>| {
            host.prepare_result_capacity(results)?;
            let evaluation = host.native_clause(name, observations)?;
            let verdict = host.verdict(&evaluation);
            let allocation_failed = host.allocation_failed(&evaluation);
            let (name, evaluation) =
                host.with_current_result(evaluation, || host.clone_name(name))?;
            let evaluation = host.before_result_push(results, evaluation)?;
            results.push(NativeEntry { name, evaluation });
            outcome.observe(verdict);
            entry = Some((verdict, allocation_failed));
            Ok(())
        };
        with_prior_results(host, results, 0, &mut current)?;
        let (verdict, allocation_failed) = entry.expect("the original native clause ran");
        if allocation_failed
            || verdict == ClauseSetVerdict::Incomplete
            || (short_circuit && verdict != ClauseSetVerdict::True)
        {
            return Ok(false);
        }
    }
    Ok(true)
}

#[implements("FR-226-AC-13", "FR-226-AC-16")]
pub(in crate::simulation::model) fn conjunction<O: std::borrow::Borrow<Observation>>(
    walk: &Walk<'_, '_>,
    clauses: &[&ClauseInfo],
    observe: impl Fn(&ClauseInfo) -> Result<AdmittedObservations<O>, ExpansionStop>,
) -> Result<Conjunction, ExpansionStop> {
    walk.discard_diagnostic_selection();
    // An empty native conjunction has no body, cache or invocation obligation.
    if clauses.is_empty() {
        return Ok(Conjunction::True);
    }
    let authority = match walk.system.source_package() {
        Some(package) => Clauses::Source(package),
        None => Clauses::Package(
            walk.diagnostic_package_clauses
                .ok_or_else(|| stop(BROKEN))?,
        ),
    };
    let host = Host {
        walk,
        clauses: authority,
        expansion: RefCell::new(None),
    };
    let mut observations: Vec<AdmittedObservations<O>> =
        walk.prepare_native_values(&mut |values| {
            let list = values.capacity(clauses.len());
            values.required(list)
        })?;
    for clause in clauses {
        let mut ready = Some(observe(clause)?);
        walk.prepare_native_values(&mut |values| {
            let ready = ready
                .take()
                .ok_or_else(|| ModelKeyExpansionError::Expansion(stop(BROKEN)))?;
            let initialized = values.push(&mut observations, ready);
            values.required(initialized)
        })?;
    }
    let mut set: Vec<(QualifiedName, &AdmittedObservations<O>)> =
        walk.prepare_native_values(&mut |values| {
            let list = values.capacity(clauses.len());
            values.required(list)
        })?;
    for (clause, observations) in clauses.iter().zip(&observations) {
        let name = match host.clone_name(&clause.qualified) {
            Ok(name) => name,
            Err(original) => return stop_call(walk, &host, original),
        };
        let mut ready = Some((name, observations));
        walk.prepare_native_values(&mut |values| {
            let ready = ready
                .take()
                .ok_or_else(|| ModelKeyExpansionError::Expansion(stop(BROKEN)))?;
            let initialized = values.push(&mut set, ready);
            values.required(initialized)
        })?;
    }
    let evaluated = (|| {
        host.check_distinct(&set)?;
        let mut invariants = Vec::new();
        let mut preconditions = Vec::new();
        let mut postconditions = Vec::new();
        for (name, observations) in &set {
            let group = match host.clause_observation(name, observations)? {
                ClauseObservation::Current => &mut invariants,
                ClauseObservation::Pre => &mut preconditions,
                ClauseObservation::Post => &mut postconditions,
            };
            host.push_metadata(group, (name, *observations))?;
        }
        host.sort_group(&mut invariants)?;
        host.sort_group(&mut preconditions)?;
        host.sort_group(&mut postconditions)?;

        let mut results = Vec::new();
        let mut outcome = NativeOutcome::default();
        if run_native_group(&host, &invariants, false, &mut results, &mut outcome)?
            && run_native_group(&host, &preconditions, true, &mut results, &mut outcome)?
        {
            run_native_group(&host, &postconditions, false, &mut results, &mut outcome)?;
        }
        Ok::<_, CallFailure>((results, outcome.finish()))
    })();
    if let Some(original) = host.expansion.borrow_mut().take() {
        return Err(original);
    }
    let (results, outcome) = match evaluated {
        Ok(original) => original,
        Err(original) => return stop_call(walk, &host, original),
    };
    match outcome {
        ClauseSetOutcome::True => Ok(Conjunction::True),
        ClauseSetOutcome::False => {
            for entry in results {
                if matches!(
                    entry.evaluation.original(),
                    DiagnosticEvaluation::Completed {
                        value: Value::Boolean(false),
                        ..
                    }
                ) {
                    for clause in clauses {
                        if let Err(original) = host.name_work(&clause.qualified, &entry.name) {
                            return stop_call(walk, &host, original);
                        }
                        if clause.qualified == entry.name {
                            return walk.prepare_native_values(&mut |values| {
                                let name = values.text(&clause.name);
                                Ok(Conjunction::False(values.required(name)?))
                            });
                        }
                    }
                }
            }
            Err(stop(BROKEN))
        }
        ClauseSetOutcome::Undecided => {
            for entry in results {
                if !matches!(
                    entry.evaluation.original(),
                    DiagnosticEvaluation::Completed {
                        value: Value::Boolean(_),
                        ..
                    }
                ) {
                    let (original, selection) = entry.evaluation.into_parts();
                    walk.hold_diagnostic_selection(selection);
                    // Keep the ORIGINAL result until imported postconditions
                    // have applied their same false-over-undecided policy.
                    return Ok(Conjunction::DiagnosticUndecided(original));
                }
            }
            Err(stop(BROKEN))
        }
        ClauseSetOutcome::Incomplete => {
            for entry in results {
                if matches!(
                    entry.evaluation.original(),
                    DiagnosticEvaluation::FamilyIncomplete { .. }
                        | DiagnosticEvaluation::Stopped {
                            cause: DiagnosticStop::KernelAccounting { .. }
                                | DiagnosticStop::Budget(_),
                            ..
                        }
                ) {
                    let (original, selection) = entry.evaluation.into_parts();
                    walk.hold_diagnostic_selection(selection);
                    return Err(walk.stop_diagnostic_clause(original));
                }
            }
            Err(stop(BROKEN))
        }
    }
}

fn stop_call<T>(
    walk: &Walk<'_, '_>,
    host: &Host<'_, '_, '_>,
    original: CallFailure,
) -> Result<T, ExpansionStop> {
    if let Some(original) = host.expansion.borrow_mut().take() {
        return Err(original);
    }
    Err(walk.diagnostic_clause_stop.ok_or_else(|| stop(BROKEN))?(
        Err(original),
    ))
}
