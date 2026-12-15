// SPDX-License-Identifier: AGPL-3.0-or-later
//! The original ClauseSet policy over funded, original native source frames.

use ix_trace_rs::implements;
use std::cell::RefCell;
use std::mem::size_of;

use filament_checked::model::state_clause::CheckedStateClause;
use filament_eval::CallFailure;
use filament_exact::Value;
use filament_semantic_value::call::InputRefusal;
use filament_semantic_value::catalog::InternalFault;
use fsl_foundation::budget::DiagnosticStop;
use fsl_foundation::diagnostic::DiagnosticEvaluation;
use fsl_semantics::model::object_environment::ReferenceOrigins;
use fsl_semantics::model::observation::{AdmittedObservations, Observation};

use super::super::contracts::Conjunction;
use super::super::domain::values::Values;
use super::super::walk::{stop, Walk};
use super::super::{ClauseInfo, ModelKeyError, ModelKeyExpansionError, BROKEN};
use crate::simulation::ExpansionStop;
use crate::value::{ClauseSetOutcome, ClauseSetPolicy};
use fsl_foundation::QualifiedName;

#[cfg(test)]
mod tests;

type Original = DiagnosticEvaluation<ReferenceOrigins>;
struct Retained<'points> {
    original: Option<Original>,
    selection: Option<crate::value::PreparedDiagnosticSelection<'points, 'points>>,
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

struct RetainedEntry<'points> {
    name: QualifiedName,
    evaluation: Retained<'points>,
}

enum Clauses<'prepared> {
    Source(&'prepared fsl_package_base::CheckedPackage),
    Package(super::super::walk::DiagnosticPackageClauses<'prepared>),
}

enum Resolved<'clause> {
    Source(&'clause CheckedStateClause),
    Package(&'clause crate::value::ProjectedClause),
}

impl Resolved<'_> {
    fn observation(&self) -> filament_checked::model::observation::Observation {
        match self {
            Self::Source(clause) => clause.observation(),
            Self::Package(projected) => projected.clause.observation(),
        }
    }
}

struct Host<'walk, 'state, 'tree, O> {
    observations: std::marker::PhantomData<O>,
    walk: &'walk Walk<'state, 'tree>,
    clauses: Clauses<'walk>,
    expansion: RefCell<Option<ExpansionStop>>,
}

impl<'walk, 'state, 'tree, O> Host<'walk, 'state, 'tree, O> {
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

    fn name_work(&self, left: &QualifiedName, right: &QualifiedName) -> Result<(), CallFailure> {
        self.metadata(&mut |values| {
            for name in [left, right] {
                let visited = values.work(1);
                values.required(visited)?;
                for segment in name.segments() {
                    let work = u64::try_from(segment.as_str().len())
                        .map_err(|_| ModelKeyError::SizeOverflow)?;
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
                    .checked_add(segment.as_str().len())
                    .ok_or(ModelKeyError::SizeOverflow)?;
            }
            // Preserve the original `::` spelling and its allocation charges.
            for _ in 0..2 {
                let retained = values.storage(length);
                values.required(retained)?;
                let work =
                    values.work(u64::try_from(length).map_err(|_| ModelKeyError::SizeOverflow)?);
                values.required(work)?;
            }
            Ok(name.render_double_colon())
        })
    }

    #[implements("FR-226-AC-13", "FR-226-AC-16")]
    fn native_clause<Q: std::borrow::Borrow<Observation>>(
        &self,
        name: &QualifiedName,
        observations: &AdmittedObservations<Q>,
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

    #[implements("FR-226-AC-13", "FR-226-AC-16")]
    fn resolve<Q>(
        &self,
        name: &QualifiedName,
        observations: &AdmittedObservations<Q>,
    ) -> Result<Resolved<'_>, CallFailure> {
        let Some(selected) = name.as_unqualified() else {
            return Err(InputRefusal::UnknownClause(self.display_name(name)?).into());
        };
        match &self.clauses {
            Clauses::Source(package) => {
                for clause in package.checked().state_clauses() {
                    self.text_work(selected, clause.name())?;
                    if clause.name() != selected {
                        continue;
                    }
                    let identical = self.metadata(&mut |values| {
                        values
                            .budget
                            .nodes_equal(clause.identity(), &observations.clause)
                    })?;
                    if !identical {
                        return Err(InputRefusal::ObservationsMismatch.into());
                    }
                    return Ok(Resolved::Source(clause));
                }
                Err(InputRefusal::UnknownClause(self.display_name(name)?).into())
            }
            Clauses::Package((_, _, clauses)) => resolve_package(
                clauses,
                selected,
                |key| {
                    self.metadata(&mut |values| {
                        values.budget.nodes_equal(key, &observations.clause)
                    })
                },
                |name| self.text_work(selected, name),
            )
            .map(Resolved::Package),
        }
    }
}

/// Equal structural keys may have distinct claim names. Preserve the exact
/// prepared declaration and its point owner for the requested name.
#[implements("FR-226-AC-13", "FR-226-AC-16")]
fn resolve_package<'a>(
    clauses: &'a [crate::value::ProjectedClause],
    selected: &str,
    mut matches_key: impl FnMut(&filament_exact::NodeKey) -> Result<bool, CallFailure>,
    mut text_work: impl FnMut(&str) -> Result<(), CallFailure>,
) -> Result<&'a crate::value::ProjectedClause, CallFailure> {
    let mut saw_key = false;
    for projected in clauses {
        if matches_key(&projected.declaration.identity)? {
            saw_key = true;
            text_work(&projected.declaration.name)?;
            if selected == projected.declaration.name {
                return Ok(projected);
            }
        }
    }
    if saw_key {
        return Err(CallFailure::Fault(InternalFault::new(
            "FR-226",
            "a-native-clause-borrows-its-original-prepared-name",
        )));
    }
    Err(InputRefusal::ObservationsMismatch.into())
}

impl<'walk, 'state, 'tree, O: std::borrow::Borrow<Observation>> ClauseSetPolicy
    for Host<'walk, 'state, 'tree, O>
{
    type Input = AdmittedObservations<O>;
    type Evaluation = Retained<'state>;
    type Entry = RetainedEntry<'state>;
    fn entry(&self, name: QualifiedName, evaluation: Self::Evaluation) -> Self::Entry {
        RetainedEntry { name, evaluation }
    }
    fn split_entry(&self, entry: Self::Entry) -> (QualifiedName, Self::Evaluation) {
        (entry.name, entry.evaluation)
    }

    #[implements("FR-226-AC-13", "FR-226-AC-16")]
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

    #[implements("FR-226-AC-13", "FR-226-AC-16")]
    fn verdict(&self, evaluation: &Retained<'state>) -> ClauseSetOutcome {
        match evaluation.original() {
            DiagnosticEvaluation::Completed {
                value: Value::Boolean(true),
                ..
            } => ClauseSetOutcome::True,
            DiagnosticEvaluation::Completed {
                value: Value::Boolean(false),
                ..
            } => ClauseSetOutcome::False,
            DiagnosticEvaluation::FamilyIncomplete { .. }
            | DiagnosticEvaluation::Stopped {
                cause: DiagnosticStop::KernelAccounting { .. } | DiagnosticStop::Budget(_),
                ..
            } => ClauseSetOutcome::Incomplete,
            DiagnosticEvaluation::Completed { .. }
            | DiagnosticEvaluation::Stopped { .. }
            | DiagnosticEvaluation::Unavailable { .. }
            | DiagnosticEvaluation::FamilyRefused { .. }
            | DiagnosticEvaluation::FamilyUndefined { .. } => ClauseSetOutcome::Undecided,
        }
    }

    fn before_push<T>(&self, values: &mut Vec<T>) -> Result<(), CallFailure> {
        self.metadata(&mut |owner| {
            let work = owner.work(1);
            owner.required(work)?;
            let admitted = owner.room(values, 1);
            owner.required(admitted)
        })
    }

    fn prepare_result_capacity<T>(&self, values: &mut Vec<T>) -> Result<(), CallFailure> {
        self.metadata(&mut |owner| {
            let permitted = owner.capacity_room(values, 1);
            owner.required(permitted)
        })
    }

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
            <Self as ClauseSetPolicy>::before_push(self, values)?;
            return Ok(evaluation);
        }
        let retain = self.walk.diagnostic_clause_storage.ok_or_else(|| {
            CallFailure::Fault(InternalFault::new(
                "diagnostic-clause-storage",
                "a-native-clause-has-its-original-first-stop-owner",
            ))
        })?;
        let (original, selection) = evaluation.into_parts();
        match retain(original, &mut || {
            <Self as ClauseSetPolicy>::before_push(self, values)
        }) {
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

    fn with_prior_results<T>(
        &self,
        results: &mut Vec<RetainedEntry<'state>>,
        index: usize,
        run: &mut dyn FnMut(&mut Vec<RetainedEntry<'state>>) -> Result<T, CallFailure>,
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
    fn prepare_name(&self, name: &QualifiedName) -> Result<Option<QualifiedName>, CallFailure> {
        <Self as ClauseSetPolicy>::clone_name(self, name).map(Some)
    }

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
                let admitted = values.text_room(segment.as_str());
                values.required(admitted)?;
            }
            Ok(name.clone())
        })
    }

    fn check_distinct(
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

    fn sort_group(
        &self,
        group: &mut [(&QualifiedName, &AdmittedObservations<O>)],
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

    fn clause_observation(
        &self,
        name: &QualifiedName,
        observations: &AdmittedObservations<O>,
    ) -> Result<filament_checked::model::observation::Observation, CallFailure> {
        Ok(self.resolve(name, observations)?.observation())
    }

    fn clause_using(
        &self,
        name: &QualifiedName,
        observations: &AdmittedObservations<O>,
        _types: &filament_semantic_value::declaration::TypeEnvironment,
        _fresh_meter: &mut dyn FnMut() -> filament_exact::Meter,
    ) -> Result<Retained<'state>, CallFailure> {
        self.native_clause(name, observations)
    }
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
        observations: std::marker::PhantomData,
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
        let name =
            match <Host<'_, '_, '_, O> as ClauseSetPolicy>::clone_name(&host, &clause.qualified) {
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
    let evaluated =
        crate::value::evaluate_clause_set_policy(&host, &set, walk.system.types, &mut || {
            walk.system.fresh_meter()
        });
    if let Some(original) = host.expansion.borrow_mut().take() {
        return Err(original);
    }
    let evaluated = match evaluated {
        Ok(original) => original,
        Err(original) => return stop_call(walk, &host, original),
    };
    match evaluated.outcome {
        ClauseSetOutcome::True => Ok(Conjunction::True),
        ClauseSetOutcome::False => {
            for entry in evaluated.results {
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
            for entry in evaluated.results {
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
            for entry in evaluated.results {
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

fn stop_call<T, O>(
    walk: &Walk<'_, '_>,
    host: &Host<'_, '_, '_, O>,
    original: CallFailure,
) -> Result<T, ExpansionStop> {
    if let Some(original) = host.expansion.borrow_mut().take() {
        return Err(original);
    }
    Err(walk.diagnostic_clause_stop.ok_or_else(|| stop(BROKEN))?(
        Err(original),
    ))
}
