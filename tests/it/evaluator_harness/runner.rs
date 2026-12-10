// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-402 "The harness": the std reference and the `no_std` interpreter as
//! `CaseEvaluator`s over the same admitted input, each run on its own 512 KiB
//! thread with a fresh meter at the case's limits and the same session limits.
//! The std evaluator is never the second side: the `no_std` side runs
//! `filament_eval::interp`.

use std::collections::{BTreeMap, BTreeSet};
use std::path::Path;
use std::sync::Arc;
use std::thread;

use filament_eval::interp::clause::{ClauseForm, ClauseRequest, Regime};
use filament_eval::interp::env::ClosureEnvironment;
use filament_eval::interp::input::InterpInput;
use filament_eval::interp::view::UnitView;
use filament_eval::interp::FunctionClosure;
use filament_eval::{CallFailure, Evaluation, Registry, SessionLimits};
use filament_eval_corpus::{
    AdmissionRefusal, Bundle, CaseAdmission, CaseEvaluator, CaseKey, CaseRecord, ComparedRecord,
    LoadRefusal, NoRecord, Report,
};
use filament_exact::Meter;
use filament_semantic_value::checking::{CheckMode, CheckingLimits};
use filament_semantic_value::object_closure::ObjectClosure;
use fsl_eval::value::CheckedPackageEvaluation;
use fsl_forms::Expression;
use fsl_foundation::QualifiedName;
use fsl_package::CheckedPackage;
use fsl_semantics::model::object_environment::ObjectEnvironment;

use super::admission::{Admitted, StdAdmission};

/// The stack FR-402 gives each run.
const STACK_BYTES: usize = 512 * 1024;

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

/// Run `work` on a thread with the FR-402 stack, as no record when it panics.
fn on_small_stack<T: Send>(work: impl FnOnce() -> T + Send) -> Result<T, NoRecord> {
    thread::scope(|scope| {
        let handle = thread::Builder::new()
            .stack_size(STACK_BYTES)
            .spawn_scoped(scope, work)
            .map_err(|error| NoRecord {
                reason: format!("thread did not start: {error}"),
            })?;
        handle.join().map_err(|_| NoRecord {
            reason: "the run panicked".to_owned(),
        })
    })
}

fn record(
    run: &Result<Evaluation, CallFailure>,
    meter: &Meter,
) -> Result<ComparedRecord, NoRecord> {
    ComparedRecord::build(run, meter).map_err(|unencodable| NoRecord {
        reason: format!("unencodable_value: {unencodable}"),
    })
}

/// The `Meter` of a run: a fresh one at the case's limits, no shared handle.
fn fresh_meter(admitted: &Admitted) -> Meter {
    Meter::new(admitted.limits())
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
        on_small_stack(|| {
            let mut meter = fresh_meter(admitted);
            let name = QualifiedName::unqualified(admitted.name()).map_err(|_| NoRecord {
                reason: "the function name is no identifier".to_owned(),
            })?;
            let run = admitted.package().call(
                &name,
                admitted.arguments().to_vec(),
                &ObjectEnvironment::default(),
                &mut meter,
            );
            record(&run, &meter)
        })?
    }
}

/// The units of `root`'s closure: `root` first, then its dependency closure.
fn unit_views(root: &CheckedPackage) -> Vec<UnitView<'_>> {
    let mut views = Vec::new();
    let mut pending = vec![root];
    let mut seen: BTreeSet<*const CheckedPackage> = BTreeSet::new();
    while let Some(package) = pending.pop() {
        if !seen.insert(std::ptr::from_ref(package)) {
            continue;
        }
        let graph = package.checker_record();
        views.push(UnitView {
            functions: graph.checked().functions(),
            scope: graph.checked().scope(),
            dispatch: graph.checked().dispatch_tables(),
        });
        pending.extend(
            package
                .dependencies()
                .values()
                .map(|dependency| &**dependency),
        );
    }
    views
}

fn environment() -> ClosureEnvironment {
    ClosureEnvironment::with_unresolved_references(ObjectClosure::default())
}

/// The `no_std` interpreter's value entry over the same admitted case.
pub(crate) struct NoStdSide<'a> {
    pub(crate) admitted: &'a AdmittedSet,
}

impl CaseEvaluator for NoStdSide<'_> {
    fn evaluate(&self, key: CaseKey<'_>, _case: &CaseRecord) -> Result<ComparedRecord, NoRecord> {
        let admitted = self.admitted.get(key)?;
        on_small_stack(|| {
            let mut meter = fresh_meter(admitted);
            let environment = environment();
            let mut registry: Registry<FunctionClosure<'_, ClosureEnvironment>> =
                Registry::new(FunctionClosure::new(unit_views(admitted.package())));
            let run = registry
                .begin_call(
                    admitted.identity().clone(),
                    admitted.arguments().to_vec(),
                    SessionLimits::default(),
                    &environment,
                    &mut meter,
                )
                .and_then(filament_eval::Session::run);
            record(&run, &meter)
        })?
    }
}

/// The three entries FR-406-AC-2 compares over the case's expression
/// `f(p0..pn)`.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) enum Entry {
    /// The std reference: `CheckedPackageEvaluation::evaluate`.
    Reference,
    /// The `no_std` value entry: `begin_expression`.
    Value,
    /// The `no_std` clause entry, expression form, in one regime.
    Clause(Regime),
}

/// The checked expression `f(p0..pn)` of an admitted case, its parameters typed
/// as `f`'s declared parameters.
fn application(
    admitted: &Admitted,
) -> Result<filament_checked::model::expression::ExpressionRecord, NoRecord> {
    let graph = admitted.package().checker_record();
    let callable = graph
        .checked()
        .functions()
        .callable(admitted.name())
        .ok_or_else(|| NoRecord {
            reason: "the function is not callable".to_owned(),
        })?;
    let parameters: Vec<(String, filament_exact::ValueType)> = callable
        .parameters()
        .iter()
        .enumerate()
        .map(|(position, (_, value_type))| (format!("p{position}"), value_type.clone()))
        .collect();
    let arguments = parameters
        .iter()
        .map(|(name, _)| Expression::name(name.clone()))
        .collect();
    graph
        .check_expression(
            parameters,
            &Expression::call(admitted.name().to_owned(), arguments),
            None,
            CheckMode::Linked,
            CheckingLimits::default(),
        )
        .map_err(|refusal| NoRecord {
            reason: format!("the application expression did not check: {refusal:?}"),
        })
}

/// One run of `entry` over the admitted case's application expression.
pub(crate) fn run_entry(admitted: &Admitted, entry: Entry) -> Result<ComparedRecord, NoRecord> {
    on_small_stack(|| {
        let expression = application(admitted)?;
        let mut meter = fresh_meter(admitted);
        let arguments = admitted.arguments().to_vec();
        let run = match entry {
            Entry::Reference => admitted.package().evaluate(
                &expression,
                arguments,
                &ObjectEnvironment::default(),
                &mut meter,
            ),
            Entry::Value | Entry::Clause(_) => {
                let environment = environment();
                let mut registry: Registry<FunctionClosure<'_, ClosureEnvironment>> =
                    Registry::new(FunctionClosure::new(unit_views(admitted.package())));
                let checked = Arc::new(expression.term().clone());
                let session = match entry {
                    Entry::Clause(regime) => registry.begin_clause(
                        ClauseRequest::new(ClauseForm::Expression(checked), regime),
                        arguments,
                        SessionLimits::default(),
                        &environment,
                        &mut meter,
                    ),
                    _ => registry.begin_expression(
                        InterpInput::Checked(checked),
                        arguments,
                        SessionLimits::default(),
                        &environment,
                        &mut meter,
                    ),
                };
                session.and_then(filament_eval::Session::run)
            }
        };
        record(&run, &meter)
    })?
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
