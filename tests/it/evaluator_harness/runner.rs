// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-402 "The harness": the std reference and the `no_std` interpreter as
//! `CaseEvaluator`s over the same admitted input. Each evaluator owns its
//! bounded route context for one case and passes only the resulting evaluation
//! to the compared-record writer.

use std::collections::BTreeMap;
use std::path::Path;
use std::sync::Arc;

use filament_eval::interp::clause::{ClauseForm, ClauseRequest, Regime};
use filament_eval::interp::env::ClosureEnvironment;
use filament_eval::interp::view::UnitView;
use filament_eval::interp::FunctionClosure;
use filament_eval_corpus::{
    AdmissionRefusal, Bundle, CaseAdmission, CaseEvaluator, CaseKey, CaseRecord, ComparedRecord,
    LoadRefusal, NoRecord, Report,
};
use filament_exact::{Bounds, Cancel, StorageBudget, StorageClass, Value};
use filament_semantic_value::checking::{CheckMode, CheckingLimits};
use fsl_eval::context::{EvalContext, StorageSettings};
use fsl_eval::value::CheckedPackageEvaluation;
use fsl_foundation::QualifiedName;
use fsl_forms::Expression;
use fsl_semantics::model::object_environment::ObjectEnvironment;

use super::admission::{Admitted, StdAdmission};

const RUNNER_STORAGE_BYTES: u64 = 256 * 1024 * 1024;

/// Every admitted case of a run, by bundle and `case_id`.
pub(crate) struct AdmittedSet {
    cases: BTreeMap<(String, String), Admitted>,
}

impl AdmittedSet {
    /// Admit every case of every bundle before any is evaluated, refusing the
    /// whole run at the first case that cannot be admitted.
    pub(crate) fn admit(bundles: &[Bundle]) -> Result<Self, AdmissionRefusal> {
        let mut cases = BTreeMap::new();
        for bundle in bundles {
            let admitted = StdAdmission.admit_all(&bundle.name, &bundle.cases)?;
            for (case, admitted) in bundle.cases.iter().zip(admitted) {
                cases.insert((bundle.name.clone(), case.case_id().to_owned()), admitted);
            }
        }
        Ok(Self { cases })
    }

    /// The admitted case of `key`.
    pub(crate) fn get(&self, key: CaseKey<'_>) -> Result<&Admitted, NoRecord> {
        self.cases
            .get(&(key.bundle.to_owned(), key.case_id.to_owned()))
            .ok_or_else(|| NoRecord {
                reason: "case was never admitted".to_owned(),
            })
    }
}

/// Why a corpus run did not reach a report.
#[derive(Debug)]
pub(crate) enum RunFailure {
    /// A bundle refused to load.
    Load(LoadRefusal),
    /// A case refused to admit.
    Admission(AdmissionRefusal),
}

/// Load each `(name, directory)` bundle, admit every case, and run both sides
/// over them: the one entry every harness test goes through.
pub(crate) fn run_bundles(
    directories: &[(&str, &Path)],
    no_std: &dyn Fn(&AdmittedSet) -> Box<dyn CaseEvaluator + '_>,
) -> Result<Report, RunFailure> {
    let bundles = directories
        .iter()
        .map(|(name, directory)| Bundle::load(name, directory))
        .collect::<Result<Vec<_>, _>>()
        .map_err(RunFailure::Load)?;
    let admitted = AdmittedSet::admit(&bundles).map_err(RunFailure::Admission)?;
    let std_side = StdSide::new(&admitted);
    let no_std_side = no_std(&admitted);
    Ok(filament_eval_corpus::run_differential(
        &bundles,
        &std_side,
        no_std_side.as_ref(),
    ))
}

/// The std reference: `CheckedPackageEvaluation::call`.
pub(crate) struct StdSide<'a> {
    admitted: &'a AdmittedSet,
}

impl<'a> StdSide<'a> {
    /// The std reference over `admitted`.
    pub(crate) fn new(admitted: &'a AdmittedSet) -> Self {
        Self { admitted }
    }
}

impl CaseEvaluator for StdSide<'_> {
    fn evaluate(&self, key: CaseKey<'_>, _case: &CaseRecord) -> Result<ComparedRecord, NoRecord> {
        let admitted = self.admitted.get(key)?;
        let bounds = Bounds::new(admitted.limits(), Cancel::new());
        let mut context = route_context(&bounds);
        let arguments = copy_arguments(admitted, context.bounds(), context.builder())?;
        let function = QualifiedName::unqualified(
            admitted.name(),
            context.bounds(),
            context.builder(),
        )
        .map_err(|error| NoRecord {
            reason: format!("the admitted function name remains bounded: {error:?}"),
        })?;
        let result = CheckedPackageEvaluation::call(
            admitted.package(),
            &function,
            arguments,
            &ObjectEnvironment::default(),
            &mut context,
        );
        compared_record(&result, &bounds)
    }
}

/// The `no_std` interpreter's value entry over the same admitted case.
pub(crate) struct NoStdSide<'a> {
    pub(crate) admitted: &'a AdmittedSet,
}

impl CaseEvaluator for NoStdSide<'_> {
    fn evaluate(&self, key: CaseKey<'_>, _case: &CaseRecord) -> Result<ComparedRecord, NoRecord> {
        let admitted = self.admitted.get(key)?;
        let bounds = Bounds::new(admitted.limits(), Cancel::new());
        let mut context = route_context(&bounds);
        let arguments = copy_arguments(admitted, context.bounds(), context.builder())?;
        let result = run_no_std_entry(admitted, Entry::Value, arguments, &mut context)?;
        compared_record(&result, &bounds)
    }
}

/// A fresh evaluator-owned route context with the case's value limits and
/// the fixture storage ceilings used by the corpus harness.
fn route_context(bounds: &Bounds) -> EvalContext<'_> {
    EvalContext::route_root(
        bounds,
        filament_eval::StorageLimits {
            pending_bytes: RUNNER_STORAGE_BYTES,
            builder_bytes: RUNNER_STORAGE_BYTES,
        },
        StorageSettings {
            builder: "storage.builder_bytes",
            pending: "storage.pending_bytes",
        },
    )
}

/// Copy the admitted arguments under the exact limits this evaluator will
/// enforce for the case.
fn copy_arguments(
    admitted: &Admitted,
    bounds: &Bounds,
    storage: &StorageBudget,
) -> Result<Vec<Value>, NoRecord> {
    admitted
        .arguments()
        .iter()
        .map(|argument| {
            argument.checked_copy(bounds, storage).map_err(|stop| NoRecord {
                reason: format!("an admitted argument remains bounded: {stop:?}"),
            })
        })
        .collect()
}

/// Serialize one bounded evaluation using its caller's value limits and a
/// finite workspace dedicated to the compared-record representation.
fn compared_record(
    result: &Result<filament_eval::Evaluation, filament_eval::CallFailure>,
    bounds: &Bounds,
) -> Result<ComparedRecord, NoRecord> {
    let storage = StorageBudget::new(StorageClass::Builder, RUNNER_STORAGE_BYTES);
    ComparedRecord::build(result, bounds, &storage).map_err(|error| NoRecord {
        reason: format!("the bounded evaluator result is recordable: {error:?}"),
    })
}

/// The checked closure over one admitted package.
fn function_closure(admitted: &Admitted) -> FunctionClosure<'_, ClosureEnvironment> {
    let checked = admitted.package().checked();
    FunctionClosure::new(vec![UnitView {
        functions: checked.functions(),
        scope: checked.scope(),
        dispatch: checked.dispatch_tables(),
    }])
}

/// Run the no-std value entry or either clause regime in an owned context.
fn run_no_std_entry(
    admitted: &Admitted,
    entry: Entry,
    arguments: Vec<Value>,
    context: &mut EvalContext<'_>,
) -> Result<Result<filament_eval::Evaluation, filament_eval::CallFailure>, NoRecord> {
    let mut registry = filament_eval::Registry::new(function_closure(admitted));
    let environment = ClosureEnvironment::default();
    let result = match entry {
        Entry::Reference => {
            return Err(NoRecord {
                reason: "the reference entry uses the standard evaluator".to_owned(),
            });
        }
        Entry::Value => registry
            .begin_call(
                admitted.identity().clone(),
                arguments,
                filament_eval::SessionLimits::default(),
                &environment,
                context.exec_mut(),
            )
            .and_then(filament_eval::Session::run),
        Entry::Clause(regime) => {
            let expression = checked_call_expression(
                admitted,
                context.bounds(),
                context.builder(),
            )?;
            let request = ClauseRequest::new(ClauseForm::Expression(expression), regime);
            registry
                .begin_clause(
                    request,
                    arguments,
                    filament_eval::SessionLimits::default(),
                    &environment,
                    context.exec_mut(),
                )
                .and_then(filament_eval::Session::run)
        }
    };
    Ok(result)
}

/// Check and own the application expression `f(p0, .., pn)` for the clause
/// entry, copying checked terms under the same context bounds as evaluation.
fn checked_call_expression(
    admitted: &Admitted,
    bounds: &Bounds,
    storage: &StorageBudget,
) -> Result<Arc<filament_checked::model::expression::CheckedExpression>, NoRecord> {
    let package = admitted.package();
    let callable = package
        .checked()
        .functions()
        .callable(admitted.name())
        .ok_or_else(|| NoRecord {
            reason: "the admitted function remains callable by name".to_owned(),
        })?;
    let names = (0..callable.parameters().len())
        .map(|index| format!("p{index}"))
        .collect::<Vec<_>>();
    let parameters = names
        .iter()
        .zip(callable.parameters())
        .map(|(name, (_, value_type))| {
            value_type
                .checked_copy(bounds, storage)
                .map(|value_type| (name.clone(), value_type))
                .map_err(|stop| NoRecord {
                    reason: format!("the checked parameter remains bounded: {stop:?}"),
                })
        })
        .collect::<Result<Vec<_>, _>>()?;
    let call = Expression::call(
        admitted.name().to_owned(),
        names.into_iter().map(Expression::name).collect(),
    );
    let record = package
        .checker_record()
        .check_expression(
            parameters,
            &call,
            Some(callable.result()),
            CheckMode::Linked,
            CheckingLimits::default(),
        )
        .map_err(|error| NoRecord {
            reason: format!("the admitted call expression checks: {error:?}"),
        })?;
    let term = record.term();
    let parameters = term
        .parameters()
        .iter()
        .map(|(name, value_type)| {
            value_type
                .checked_copy(bounds, storage)
                .map(|value_type| (name.clone(), value_type))
                .map_err(|stop| NoRecord {
                    reason: format!("the checked expression parameter remains bounded: {stop:?}"),
                })
        })
        .collect::<Result<Vec<_>, _>>()?;
    let body = term
        .body()
        .checked_copy(bounds, storage)
        .map_err(|stop| NoRecord {
            reason: format!("the checked call body remains bounded: {stop:?}"),
        })?;
    let formed_units = term
        .formed_units()
        .checked_copy(bounds, storage)
        .map_err(|stop| NoRecord {
            reason: format!("the checked call units remain bounded: {stop:?}"),
        })?;
    Ok(Arc::new(filament_checked::construct::checked_expression(
        parameters,
        body,
        term.slots(),
        formed_units,
    )))
}

/// The three entries FR-406-AC-2 compares over the case's expression
/// `f(p0..pn)`.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) enum Entry {
    /// The std reference entry.
    Reference,
    /// The `no_std` value entry: `begin_expression`.
    Value,
    /// The `no_std` clause entry, expression form, in one regime.
    Clause(Regime),
}

/// One run of `entry` over the admitted case's application expression.
pub(crate) fn run_entry(admitted: &Admitted, entry: Entry) -> Result<ComparedRecord, NoRecord> {
    let bounds = Bounds::new(admitted.limits(), Cancel::new());
    let mut context = route_context(&bounds);
    let arguments = copy_arguments(admitted, context.bounds(), context.builder())?;
    let result = match entry {
        Entry::Reference => {
            let function = QualifiedName::unqualified(
                admitted.name(),
                context.bounds(),
                context.builder(),
            )
            .map_err(|error| NoRecord {
                reason: format!("the admitted function name remains bounded: {error:?}"),
            })?;
            CheckedPackageEvaluation::call(
                admitted.package(),
                &function,
                arguments,
                &ObjectEnvironment::default(),
                &mut context,
            )
        }
        Entry::Value | Entry::Clause(_) => {
            run_no_std_entry(admitted, entry, arguments, &mut context)?
        }
    };
    compared_record(&result, &bounds)
}

/// A case's `Value` of the first integer result, for the hand-derived tables.
pub(crate) fn completed_integer(record: &ComparedRecord) -> Option<String> {
    let result = record.as_value().get("result")?;
    if result.get("kind")?.as_str()? != "evaluation" {
        return None;
    }
    let outcome = result.get("outcome")?;
    if outcome.get("arm")?.as_str()? != "completed" {
        return None;
    }
    Some(outcome.get("value")?.get("integer")?.as_str()?.to_owned())
}
