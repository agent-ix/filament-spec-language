// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-279, FR-294, FR-296 (TC-760, TC-778, TC-781): the execution-backend
//! seam over the spine-run fixture, function path.
use super::*;
use crate::spine::call_location_fixture::location;
use crate::spine::run;
use crate::spine::DependencyInput;
use filament_eval::{
    CallFailure, Evaluation, ExecutionBackendChoice, PrepareLimitReached, PrepareSetting,
    UnsupportedCause, UnsupportedEntry, UntranslatableConstruct,
};
use filament_exact::{Cancel, CancelCause, Integer, Value};
use filament_semantic_value::catalog::projection::{FieldFormatter, ProjectionFailure};
use filament_semantic_value::catalog::CatalogCode;
use filament_semantic_value::catalog::{Category, InternalFault};
use filament_semantic_value::incomplete::IncompleteCoded;
use filament_semantic_value::supplied_stop::{SuppliedLimits, SuppliedRun};
use fsl_eval::execution::{
    CallLimits, EntrySelection, ExecuteLimits, ExecuteRequest, ExecuteSelection, ExecutionBackend,
    Interpreter, PrepareFailure, PrepareLimits, PrepareMeter, PreparedCall, PreparedEntries,
    SuppliedBackends,
};
use fsl_eval::value::CheckedPackageEvaluation;
use fsl_foundation::diagnostic::LimitExceeded;
use fsl_eval::context::EvalContext;
use fsl_foundation::QualifiedName;
use fsl_foundation::{Setting, SourceIdentity};
use fsl_replay_base::limits::CallerLimitsExt as _;
use fsl_semantics::model::observation::AdmittedObservations;
use ix_trace_rs::trace;
use std::cell::Cell;
use std::rc::Rc;
use std::sync::atomic::{AtomicUsize, Ordering};
use std::sync::{Arc, Mutex};

#[derive(Debug)]
struct RunFieldCause;

impl IncompleteCoded for RunFieldCause {
    fn catalog_code(&self) -> CatalogCode {
        CatalogCode::new("incomplete_population", "missing-required-artifact")
    }

    fn project_incomplete_fields(
        &self,
        output: &mut FieldFormatter<'_>,
    ) -> Result<Option<()>, ProjectionFailure> {
        output.text("member", "sender")?;
        Ok(Some(()))
    }
}

#[derive(Clone, Copy)]
struct RunFieldBackend;

struct RunFieldPrepared;

impl ExecutionBackend for RunFieldBackend {
    fn backend_kind(&self) -> filament_eval::ExecutionBackendChoice {
        filament_eval::ExecutionBackendChoice::Jit
    }

    type Prepared<'p> = RunFieldPrepared;

    fn prepare<'p>(
        &self,
        _package: &'p fsl_package::CheckedPackage,
        _entries: &[EntrySelection],
        _limits: &PrepareLimits,
        cancel: &Cancel,
    ) -> Result<Self::Prepared<'p>, PrepareFailure> {
        if let Some(cause) = cancel.cause() {
            return Err(PrepareFailure::Cancelled(cause));
        }
        Ok(RunFieldPrepared)
    }
}

impl PreparedEntries for RunFieldPrepared {
    fn evaluate_expression(
        &self,
        _expression: &filament_checked::model::expression::ExpressionRecord,
        _arguments: &[Value],
        _environment: &ObjectEnvironment,
        _limits: &fsl_eval::execution::CallLimits,
        _ctx: &mut EvalContext<'_>,
        _cancel: &Cancel,
    ) -> Result<Evaluation, CallFailure> {
        Err(CallFailure::Unsupported(filament_eval::UnsupportedEntry {
            backend: ExecutionBackendChoice::Jit,
            cause: filament_eval::UnsupportedCause::Untranslatable {
                construct: filament_eval::UntranslatableConstruct::ExpressionForm(
                    "standalone-expression-entry".into(),
                ),
                location: filament_semantic_value::location::ExpressionLocation::at(
                    filament_semantic_value::location::ExpressionOwner::Expression,
                    &[],
                ),
            },
        }))
    }

    fn unsupported(&self) -> &[(EntrySelection, UnsupportedEntry)] {
        &[]
    }

    fn call(&self, request: PreparedCall<'_, '_>) -> Result<Evaluation, CallFailure> {
        Ok(Evaluation {
            outcome: filament_eval::FamilyOutcome::FamilyEvaluated(
                filament_eval::FamilyResult::Incomplete(Box::new(RunFieldCause)),
            ),
            location: None,
            losses: Vec::new(),
            stop: None,
            peak_live_occurrences: 0,
        })
    }

    fn evaluate(
        &self,
        _clause: &QualifiedName,
        _input: &AdmittedObservations,
        _ctx: &mut EvalContext<'_>,
        _cancel: &Cancel,
    ) -> Result<Evaluation, CallFailure> {
        Err(CallFailure::Fault(InternalFault::new(
            "execution-test",
            "unexpected-clause-entry",
        )))
    }
}

const FIXTURE: &str = include_str!("../../../../tests/fixtures/spine-run.native");

fn checked() -> front_end::CheckedUnit {
    checked_source("spine-run.native", FIXTURE)
}

fn checked_source(path: &str, text: &str) -> front_end::CheckedUnit {
    let source = SourceIdentity::new("agent-ix", "execution-seam");
    let cancel = Cancel::new();
    let bounds = crate::route::test_bounds();
    let storage = filament_exact::StorageBudget::new(
        filament_exact::StorageClass::Builder,
        crate::route::DEFAULT_BUILDER_BYTES,
    );
    let parsed = front_end::parse(
        &front_end::ParseRequest {
            source: &source,
            path,
            bytes: text.as_bytes(),
        },
        Default::default(),
        &cancel,
    )
    .expect("parses")
    .into_value();
    let models = front_end::select(
        &parsed,
        &fsl_semantics::model::intake::ModelPackageInput::new(),
        Default::default(),
        &bounds,
        &storage,
    )
    .expect("selects")
    .into_value();
    front_end::check::<fsl_package::UseEmissionBudget>(
        &parsed,
        crate::spine::UnitCheckOptions::new(
            "fixture".to_owned(),
            &models,
            &DependencyInput::default(),
            SpineLimits::default(),
            &bounds,
            &storage,
        ),
    )
    .expect("checks")
    .into_value()
}

fn name(function: &str) -> QualifiedName {
    let bounds = crate::route::test_bounds();
    let storage = filament_exact::StorageBudget::new(
        filament_exact::StorageClass::Builder,
        crate::route::DEFAULT_BUILDER_BYTES,
    );
    QualifiedName::unqualified(function, &bounds, &storage).expect("an identifier")
}

fn integer(value: i64) -> Value {
    Value::Integer(Integer::from(value))
}

fn integer_text(value: &Integer) -> String {
    let bounds = crate::route::test_bounds();
    let storage = filament_exact::StorageBudget::new(
        filament_exact::StorageClass::Builder,
        crate::route::DEFAULT_BUILDER_BYTES,
    );
    value.to_decimal_text(&bounds, &storage).unwrap().as_str().to_owned()
}

fn copy_value(value: &Value) -> Value {
    let bounds = crate::route::test_bounds();
    let storage = filament_exact::StorageBudget::new(
        filament_exact::StorageClass::Builder,
        crate::route::DEFAULT_BUILDER_BYTES,
    );
    value.checked_copy(&bounds, &storage).expect("fixture value copy")
}

fn copy_value_type(value_type: &filament_exact::ValueType) -> filament_exact::ValueType {
    let bounds = crate::route::test_bounds();
    let storage = filament_exact::StorageBudget::new(
        filament_exact::StorageClass::Builder,
        crate::route::DEFAULT_BUILDER_BYTES,
    );
    value_type.checked_copy(&bounds, &storage).expect("type copy")
}

fn copy_unsupported_cause(cause: &UnsupportedCause) -> UnsupportedCause {
    match cause {
        UnsupportedCause::NotSupplied => UnsupportedCause::NotSupplied,
        UnsupportedCause::EnvironmentRefused(refusal) => {
            UnsupportedCause::EnvironmentRefused(*refusal)
        }
        UnsupportedCause::Untranslatable { construct, location } => {
            let bounds = crate::route::test_bounds();
            let storage = filament_exact::StorageBudget::new(
                filament_exact::StorageClass::Builder,
                crate::route::DEFAULT_BUILDER_BYTES,
            );
            let construct = match construct {
                UntranslatableConstruct::ExpressionForm(name) => {
                    UntranslatableConstruct::ExpressionForm(name.clone())
                }
                UntranslatableConstruct::ValueType(value_type) => {
                    UntranslatableConstruct::ValueType(Box::new(
                        value_type.checked_copy(&bounds, &storage).expect("type copy"),
                    ))
                }
                UntranslatableConstruct::Operation(key) => {
                    UntranslatableConstruct::Operation(key.clone())
                }
            };
            UnsupportedCause::Untranslatable {
                construct,
                location: location.clone(),
            }
        }
    }
}

fn copy_unsupported_entry(entry: &UnsupportedEntry) -> UnsupportedEntry {
    UnsupportedEntry {
        backend: entry.backend,
        cause: copy_unsupported_cause(&entry.cause),
    }
}

fn request(
    function: &str,
    arguments: Vec<Value>,
    backend: ExecutionBackendChoice,
) -> ExecuteRequest {
    ExecuteRequest {
        selection: ExecuteSelection::Function {
            name: name(function),
            arguments,
            environment: ObjectEnvironment::default(),
        },
        backend,
    }
}

fn limits() -> ExecuteLimits {
    ExecuteLimits {
        prepare: PrepareLimits::default(),
        session: Default::default(),
    }
}

fn supplied(limits: SuppliedLimits, cancel: Cancel) -> SuppliedRun {
    let bounds = filament_exact::Bounds::new(crate::route::test_limits(), cancel);
    let storage = filament_exact::StorageBudget::new(
        filament_exact::StorageClass::Builder,
        crate::route::DEFAULT_BUILDER_BYTES,
    );
    SuppliedRun::new(limits, bounds, storage).expect("bounded supplied resources initialize")
}

fn direct(
    unit: &front_end::CheckedUnit,
    function: &str,
    arguments: Vec<Value>,
) -> Result<Evaluation, CallFailure> {
    let bounds = crate::route::test_bounds();
    let exec = crate::route::route_exec(&bounds);
    let mut ctx = crate::route::route_ctx(&bounds, filament_eval::StorageLimits::default());
    unit.package().call(
        &name(function),
        arguments,
        &ObjectEnvironment::default(),
        &mut ctx,
    )
}

/// A test backend standing in for `aot` or `jit`. It runs the interpreter
/// for the entries it supports, lists `unsupported` entries as such, and
/// counts its `prepare` calls and the calls that reach the interpreter.
struct Stub {
    kind: ExecutionBackendChoice,
    unsupported: Vec<(QualifiedName, UnsupportedCause)>,
    prepared: Cell<usize>,
    interpreted: Rc<Cell<usize>>,
    refuse: Option<PrepareFailure>,
}

impl Stub {
    fn new() -> Self {
        Self {
            kind: ExecutionBackendChoice::Jit,
            unsupported: Vec::new(),
            prepared: Cell::new(0),
            interpreted: Rc::new(Cell::new(0)),
            refuse: None,
        }
    }
}

struct StubPrepared<'p> {
    interpreted: Rc<Cell<usize>>,
    inner: <Interpreter as ExecutionBackend>::Prepared<'p>,
    unsupported: Vec<(EntrySelection, UnsupportedEntry)>,
}

impl ExecutionBackend for Stub {
    fn backend_kind(&self) -> filament_eval::ExecutionBackendChoice {
        self.kind
    }

    type Prepared<'p> = StubPrepared<'p>;

    fn prepare<'p>(
        &self,
        package: &'p CheckedPackage,
        entries: &[EntrySelection],
        limits: &PrepareLimits,
        cancel: &Cancel,
    ) -> Result<Self::Prepared<'p>, PrepareFailure> {
        self.prepared.set(self.prepared.get() + 1);
        if let Some(failure) = &self.refuse {
            return Err(failure.clone());
        }
        let inner = Interpreter.prepare(package, entries, limits, cancel)?;
        let unsupported = entries
            .iter()
            .filter_map(|entry| {
                let function = entry.name()?;
                self.unsupported
                    .iter()
                    .find(|(listed, _)| listed == function)
                    .map(|(_, cause)| {
                        (
                            entry.clone(),
                            UnsupportedEntry {
                                backend: ExecutionBackendChoice::Jit,
                            cause: copy_unsupported_cause(cause),
                            },
                        )
                    })
            })
            .collect();
        Ok(StubPrepared {
            interpreted: Rc::clone(&self.interpreted),
            inner,
            unsupported,
        })
    }
}

impl PreparedEntries for StubPrepared<'_> {
    fn unsupported(&self) -> &[(EntrySelection, UnsupportedEntry)] {
        &self.unsupported
    }

    fn call(&self, request: PreparedCall<'_, '_>) -> Result<Evaluation, CallFailure> {
        let PreparedCall {
            entry,
            arguments,
            environment,
            limits,
            ctx,
            run,
            cancel,
        } = request;
        if let Some((_, unsupported)) = self
            .unsupported
            .iter()
            .find(|(listed, _)| listed.name() == Some(entry))
        {
            return Err(CallFailure::Unsupported(copy_unsupported_entry(unsupported)));
        }
        self.interpreted.set(self.interpreted.get() + 1);
        self.inner.call(PreparedCall {
            entry,
            arguments,
            environment,
            limits,
            ctx,
            run,
            cancel,
        })
    }

    fn evaluate(
        &self,
        clause: &QualifiedName,
        input: &AdmittedObservations,
        ctx: &mut EvalContext<'_>,
        cancel: &Cancel,
    ) -> Result<Evaluation, CallFailure> {
        if let Some((_, unsupported)) = self
            .unsupported
            .iter()
            .find(|(listed, _)| listed.name() == Some(clause))
        {
            return Err(CallFailure::Unsupported(copy_unsupported_entry(unsupported)));
        }
        self.interpreted.set(self.interpreted.get() + 1);
        self.inner.evaluate(clause, input, ctx, cancel)
    }

    fn evaluate_expression(
        &self,
        expression: &filament_checked::model::expression::ExpressionRecord,
        arguments: &[Value],
        environment: &ObjectEnvironment,
        limits: &CallLimits,
        ctx: &mut EvalContext<'_>,
        cancel: &Cancel,
    ) -> Result<Evaluation, CallFailure> {
        if let Some((_, unsupported)) = self
            .unsupported
            .iter()
            .find(|(listed, _)| listed.kind() == fsl_eval::execution::EntryKind::Expression)
        {
            return Err(CallFailure::Unsupported(copy_unsupported_entry(unsupported)));
        }
        self.interpreted.set(self.interpreted.get() + 1);
        self.inner
            .evaluate_expression(expression, arguments, environment, limits, ctx, cancel)
    }
}

fn seven_is_7(result: &Result<Evaluation, CallFailure>) {
    match result {
        Ok(Evaluation {
            outcome: FamilyOutcome::Evaluated(Outcome::Completed(Value::Integer(value))),
            ..
        }) => assert_eq!(*value, Integer::from(7_i64)),
        other => panic!("expected the integer 7, got {other:?}"),
    }
}

/// FR-279-AC-1 and FR-294-AC-1 (function half): `execute` on the interpreter
/// returns what `CheckedPackage::call` returns for `lt(5, 3)`, `flag(1)` and
/// `id(4)`, and the same `CallFailure::Input` for `id(12)`.
#[trace("TC-760", "FR-279-AC-1")]
#[trace("TC-778", "FR-294-AC-1")]
#[test]
fn the_interpreter_returns_what_the_package_call_returns() {
    let bounds = crate::route::test_bounds();
    let exec = crate::route::route_exec(&bounds);
    let cancel = Cancel::new();
    let unit = checked();
    let mut ctx = crate::route::route_ctx(&bounds, filament_eval::StorageLimits::default());
    let cases = [
        ("lt", vec![integer(5), integer(3)]),
        ("flag", vec![Value::Boolean(true)]),
        ("id", vec![integer(4)]),
        ("id", vec![integer(12)]),
    ];
    for (function, arguments) in cases {
        let through = fsl_eval::execution::execute(
            unit.package(),
            &request(
                function,
                arguments.iter().map(copy_value).collect(),
                ExecutionBackendChoice::Interpreter,
            ),
            &SuppliedBackends::default(),
            &limits(),
            &mut ctx,
            &mut supplied(SuppliedLimits::default(), cancel.clone()),
            &cancel,
        )
        .map(|executed| executed.evaluation);
        let expected = direct(&unit, function, arguments);
        assert_eq!(
            format!("{through:?}"),
            format!("{expected:?}"),
            "{function}"
        );
    }
    let lt = fsl_eval::execution::execute(
        unit.package(),
        &request(
            "lt",
            vec![integer(5), integer(3)],
            ExecutionBackendChoice::Interpreter,
        ),
        &SuppliedBackends::default(),
        &limits(),
        &mut ctx,
        &mut supplied(SuppliedLimits::default(), cancel.clone()),
        &cancel,
    )
    .map(|executed| executed.evaluation);
    assert!(matches!(
        lt,
        Ok(Evaluation {
            outcome: FamilyOutcome::Evaluated(Outcome::Completed(Value::Boolean(false))),
            ..
        })
    ));
    let refused = fsl_eval::execution::execute(
        unit.package(),
        &request("id", vec![integer(12)], ExecutionBackendChoice::Interpreter),
        &SuppliedBackends::default(),
        &limits(),
        &mut ctx,
        &mut supplied(SuppliedLimits::default(), cancel.clone()),
        &cancel,
    )
    .map(|executed| executed.evaluation);
    assert!(matches!(refused, Err(CallFailure::Input(_))), "{refused:?}");
}

/// The `outcome` member `spine-run-result/1` renders for a completed or
/// incomplete call (FR-100): the member the CLI writes for these outcomes.
fn document_outcome(outcome: &CallOutcome) -> serde_json::Value {
    match outcome {
        CallOutcome::Completed(CallValue::Boolean(value)) => {
            serde_json::json!({"kind": "completed", "value": {"kind": "boolean", "value": value}})
        }
        CallOutcome::Completed(CallValue::Integer(value)) => serde_json::json!({
            "kind": "completed",
            "value": {"kind": "integer", "decimal": integer_text(value)},
        }),
        CallOutcome::Incomplete(incomplete) => {
            serde_json::json!({
                "kind": "incomplete",
                "cause": incomplete.stop.cause.as_str(),
                "setting": incomplete.stop.setting,
                "value": incomplete.stop.bound.map(|bound| bound.to_string()),
            })
        }
        other => panic!("the AC-1, AC-4 and AC-6 requests complete or stop: {other:?}"),
    }
}

/// FR-279-AC-3: for the FR-100-AC-1 request (`seven` -> 7), the FR-100-AC-4
/// requests (`lt`, `flag`, `id`) and the FR-100-AC-6 request (`seven` under
/// a one-bit integer limit), the `outcome` member of the run document equals
/// the rendering of `execute`'s result for the same source, function,
/// arguments and value limits.
#[trace("TC-760", "FR-279-AC-3")]
#[test]
fn the_run_outcome_is_the_rendering_of_executes_result() {
    let cancel = Cancel::new();
    let unit = checked();
    let sources = vec![unit.source().clone()];
    let finite = crate::route::test_limits();
    let one_bit = filament_exact::ValueLimits {
        integer_bits: 1,
        ..finite
    };
    let cases = [
        ("seven", vec![], vec![], finite, "completed"),
        (
            "lt",
            vec![("b", integer(3)), ("a", integer(5))],
            vec![integer(5), integer(3)],
            finite,
            "completed",
        ),
        (
            "flag",
            vec![("b", Value::Boolean(true))],
            vec![Value::Boolean(true)],
            finite,
            "completed",
        ),
        (
            "id",
            vec![("x", integer(4))],
            vec![integer(4)],
            finite,
            "completed",
        ),
        ("seven", vec![], vec![], one_bit, "incomplete"),
    ];
    let expected = [
        serde_json::json!({"kind": "completed", "value": {"kind": "integer", "decimal": "7"}}),
        serde_json::json!({"kind": "completed", "value": {"kind": "boolean", "value": false}}),
        serde_json::json!({"kind": "completed", "value": {"kind": "boolean", "value": true}}),
        serde_json::json!({"kind": "completed", "value": {"kind": "integer", "decimal": "4"}}),
        serde_json::json!({
            "kind": "incomplete",
            "cause": "value-limit",
            "setting": "value.integer_bits",
            "value": "1",
        }),
    ];
    for ((function, named, values, limits, kind), expected) in cases.into_iter().zip(expected) {
        let call = Call::new(
            function.to_owned(),
            named
                .iter()
                .map(|(parameter, value)| CallArgument {
                    parameter: (*parameter).to_owned(),
                    value: copy_value(value),
                })
                .collect(),
            limits,
            Default::default(),
        );
        let ran = run::<fsl_package::UseEmissionBudget>(crate::RunRequest::new(
            crate::CompileUnit {
                source: SourceIdentity::new("agent-ix", "execution-seam"),
                package_name: "fixture".to_owned(),
                path: "spine-run.native",
                bytes: FIXTURE.as_bytes(),
            },
            &fsl_semantics::model::intake::ModelPackageInput::new(),
            &DependencyInput::default(),
            SpineLimits::default(),
            &call,
            &ObjectEnvironment::default(),
            &Cancel::new(),
        ))
        .map(|execution| execution.outcome)
        .expect("the request completes or stops incomplete");
        let execute_limits = self::limits();
        let bounds = crate::route::route_bounds(limits, &cancel);
        let exec = crate::route::route_exec(&bounds);
        let mut ctx = crate::route::route_ctx(&bounds, filament_eval::StorageLimits::default());
        let evaluation = fsl_eval::execution::execute(
            unit.package(),
            &request(function, values, ExecutionBackendChoice::Interpreter),
            &SuppliedBackends::default(),
            &execute_limits,
            &mut ctx,
            &mut supplied(SuppliedLimits::default(), cancel.clone()),
            &cancel,
        )
        .map(|executed| executed.evaluation)
        .expect("the interpreter completes or reports incomplete");
        let rendered =
            convert_outcome(evaluation, unit.package().checker_record(), &sources, &exec)
                .expect("the evaluation renders");
        assert_eq!(
            document_outcome(&ran),
            document_outcome(&rendered),
            "{function}"
        );
        assert_eq!(document_outcome(&ran), expected, "{function} {kind}");
    }
}

/// FR-285-AC-6: a supplied `aot` stand-in whose `prepare` reaches
/// `prepare.compile_work_units` yields `CallFailure::Limit` naming that
/// setting, category incomplete, exit 22.
#[trace("TC-769", "FR-285-AC-6")]
#[test]
fn a_compile_work_units_stop_exits_22() {
    let bounds = crate::route::test_bounds();
    let exec = crate::route::route_exec(&bounds);
    let mut ctx = crate::route::route_ctx(&bounds, filament_eval::StorageLimits::default());
    let cancel = Cancel::new();
    let unit = checked();
    let mut aot = Stub::new();
    aot.kind = ExecutionBackendChoice::Aot;
    aot.refuse = Some(PrepareFailure::Limit(LimitExceeded::new(
        Setting::PrepareCompileWorkUnits,
        1,
        2,
    )));
    let backends = SuppliedBackends {
        aot: Some(&aot),
        jit: None,
    };
    let failure = fsl_eval::execution::execute(
        unit.package(),
        &request("seven", vec![], ExecutionBackendChoice::Aot),
        &backends,
        &limits(),
        &mut ctx,
        &mut supplied(SuppliedLimits::default(), cancel.clone()),
        &cancel,
    )
    .expect_err("prepare reached its limit");
    match &failure {
        CallFailure::Limit(reached) => {
            assert_eq!(reached.setting.name(), "prepare.compile_work_units");
        }
        other => panic!("expected Limit, got {other:?}"),
    }
    assert_eq!(failure.category(), Category::Incomplete);
    assert_eq!(failure.category().exit_code(), 22);
}

/// FR-279-AC-4: a supplied `aot` stand-in whose `prepare` reaches
/// `prepare.code_bytes` yields `CallFailure::Limit` with the leaf's record,
/// category incomplete (exit 22); a `Fault` keeps its `InternalFault`.
#[trace("TC-760", "FR-279-AC-4")]
#[test]
fn a_prepare_limit_and_a_prepare_fault_reach_the_call_failure() {
    let bounds = crate::route::test_bounds();
    let exec = crate::route::route_exec(&bounds);
    let mut ctx = crate::route::route_ctx(&bounds, filament_eval::StorageLimits::default());
    let cancel = Cancel::new();
    let unit = checked();
    let mut aot = Stub::new();
    aot.kind = ExecutionBackendChoice::Aot;
    aot.refuse = Some(PrepareFailure::Limit(LimitExceeded::new(
        Setting::PrepareCodeBytes,
        1,
        2,
    )));
    let backends = SuppliedBackends {
        aot: Some(&aot),
        jit: None,
    };
    let failure = fsl_eval::execution::execute(
        unit.package(),
        &request("seven", vec![], ExecutionBackendChoice::Aot),
        &backends,
        &limits(),
        &mut ctx,
        &mut supplied(SuppliedLimits::default(), cancel.clone()),
        &cancel,
    )
    .expect_err("prepare reached its limit");
    let expected = PrepareLimitReached {
        setting: PrepareSetting::CodeBytes,
        bound: 1,
        actual: 2,
    };
    assert_eq!(failure.category(), Category::Incomplete);
    assert_eq!(failure.category().exit_code(), 22);
    match &failure {
        CallFailure::Limit(reached) => {
            assert_eq!(*reached, expected);
            assert_eq!(reached.setting.name(), "prepare.code_bytes");
            assert_eq!(reached.code(), "stage_limit_exceeded");
        }
        other => panic!("expected Limit, got {other:?}"),
    }
    let refusal = convert_call_failure(failure, &exec);
    assert_eq!(refusal.code(), Code::StageLimitExceeded);
    assert_eq!(refusal.category(), Category::Incomplete);

    let fault = InternalFault::new("aot", "prepare-broke");
    aot.refuse = Some(PrepareFailure::Fault(fault.clone()));
    let backends = SuppliedBackends {
        aot: Some(&aot),
        jit: None,
    };
    let failure = fsl_eval::execution::execute(
        unit.package(),
        &request("seven", vec![], ExecutionBackendChoice::Aot),
        &backends,
        &limits(),
        &mut ctx,
        &mut supplied(SuppliedLimits::default(), cancel.clone()),
        &cancel,
    )
    .expect_err("prepare faulted");
    assert!(
        matches!(failure, CallFailure::Fault(ref got) if *got == fault),
        "{failure:?}"
    );
}

/// FR-279-AC-4: a prepare limit naming a setting that is not a prepare
/// setting, or a counter past `u64`, is a backend fault, never a prepare limit
/// of another setting.
#[trace("TC-760", "FR-279-AC-4")]
#[test]
fn a_limit_that_is_not_a_prepare_limit_is_a_fault() {
    let bounds = crate::route::test_bounds();
    let exec = crate::route::route_exec(&bounds);
    let mut ctx = crate::route::route_ctx(&bounds, filament_eval::StorageLimits::default());
    let cancel = Cancel::new();
    let unit = checked();
    for limit in [
        LimitExceeded::new(Setting::S1InputBytes, 1, 2),
        LimitExceeded::new(Setting::PrepareCodeBytes, 1, u128::from(u64::MAX) + 1),
    ] {
        let mut aot = Stub::new();
        aot.kind = ExecutionBackendChoice::Aot;
        aot.refuse = Some(PrepareFailure::Limit(limit));
        let backends = SuppliedBackends {
            aot: Some(&aot),
            jit: None,
        };
        let failure = fsl_eval::execution::execute(
            unit.package(),
            &request("seven", vec![], ExecutionBackendChoice::Aot),
            &backends,
            &limits(),
            &mut ctx,
            &mut supplied(SuppliedLimits::default(), cancel.clone()),
            &cancel,
        )
        .expect_err("the limit is not a prepare limit");
        assert!(matches!(failure, CallFailure::Fault(_)), "{failure:?}");
    }
}

/// FR-279-AC-5: over FR-100-AC-4's unit, `execute` with the interpreter for
/// `id(4)` under `supplied.admission_work_units` 0 returns the same
/// `CallFailure::Supplied` that `call_supplied` returns under a supplied-value
/// run with those limits, while `SuppliedLimits::default()` returns the
/// `Evaluation` of FR-279-AC-1. (The `compile_fail` doctest for
/// `ExecuteLimits` without `accounting` is in `fsl_eval::execution`.)
#[trace("TC-760", "FR-279-AC-5")]
#[test]
fn supplied_limits_reach_the_function_call() {
    let bounds = crate::route::test_bounds();
    let exec = crate::route::route_exec(&bounds);
    let mut ctx = crate::route::route_ctx(&bounds, filament_eval::StorageLimits::default());
    let cancel = Cancel::new();
    let unit = checked();
    let tight = SuppliedLimits::default().with_admission_work_units(0);
    let execute_limits = limits();
    let mut through_run = supplied(tight, cancel.clone());
    let through = fsl_eval::execution::execute(
                unit.package(),
                &request("id", vec![integer(4)], ExecutionBackendChoice::Interpreter),
                &SuppliedBackends::default(),
                &execute_limits,
                &mut ctx,
                &mut through_run,
                &cancel,
            )
            .map(|executed| executed.evaluation);
    let mut expected_run = supplied(tight, Cancel::new());
    let expected = unit.package().call_supplied(
            &name("id"),
            vec![integer(4)],
            &ObjectEnvironment::default(),
            &mut ctx,
            &mut expected_run,
        );
    assert!(
        matches!(through, Err(CallFailure::Supplied(_))),
        "{through:?}"
    );
    assert_eq!(format!("{through:?}"), format!("{expected:?}"));

    let default = fsl_eval::execution::execute(
        unit.package(),
        &request("id", vec![integer(4)], ExecutionBackendChoice::Interpreter),
        &SuppliedBackends::default(),
        &limits(),
        &mut ctx,
        &mut supplied(SuppliedLimits::default(), cancel.clone()),
        &cancel,
    )
    .map(|executed| executed.evaluation);
    assert_eq!(
        format!("{default:?}"),
        format!("{:?}", direct(&unit, "id", vec![integer(4)]))
    );
}

fn selected(functions: &[&str]) -> Vec<EntrySelection> {
    functions
        .iter()
        .map(|function| EntrySelection::function(name(function)))
        .collect()
}

/// FR-294-AC-3: a `jit` stand-in that cannot run the third of three selected
/// entries prepares `Ok`, lists exactly that entry, runs the other two as the
/// interpreter does, and returns `Unsupported` for the third.
#[trace("TC-778", "FR-294-AC-3")]
#[test]
fn an_untranslatable_entry_is_listed_and_the_others_run() {
    let unit = checked();
    let cause = UnsupportedCause::Untranslatable {
        construct: UntranslatableConstruct::ExpressionForm("let".to_owned()),
        location: location(),
    };
    let mut jit = Stub::new();
    jit.unsupported = vec![(name("id"), copy_unsupported_cause(&cause))];
    let entries = selected(&["lt", "flag", "id"]);
    let prepared = jit
        .prepare(
            unit.package(),
            &entries,
            &PrepareLimits::default(),
            &Cancel::new(),
        )
        .expect("an unsupported entry does not fail prepare");
    let expected = UnsupportedEntry {
        backend: ExecutionBackendChoice::Jit,
        cause,
    };
    assert_eq!(
        prepared.unsupported(),
        &[(entries[2].clone(), copy_unsupported_entry(&expected))]
    );
    let call = |entry: &EntrySelection, arguments: &[Value]| {
        let cancel = Cancel::new();
        let supplied = SuppliedLimits::default();
        let mut run = self::supplied(supplied, cancel.clone());
        let bounds = crate::route::test_bounds();
        let mut ctx = crate::route::route_ctx(&bounds, filament_eval::StorageLimits::default());
        let environment = ObjectEnvironment::default();
        let limits = CallLimits {
            session: Default::default(),
        };
        prepared.call(PreparedCall {
            entry: entry.name().expect("selected call entries are named"),
            arguments,
            environment: &environment,
            limits: &limits,
            ctx: &mut ctx,
            run: &mut run,
            cancel: &cancel,
        })
    };
    let lt = call(&entries[0], &[integer(5), integer(3)]);
    assert_eq!(
        format!("{lt:?}"),
        format!("{:?}", direct(&unit, "lt", vec![integer(5), integer(3)]))
    );
    let flag = call(&entries[1], &[Value::Boolean(true)]);
    assert_eq!(
        format!("{flag:?}"),
        format!("{:?}", direct(&unit, "flag", vec![Value::Boolean(true)]))
    );
    assert_eq!(
        call(&entries[2], &[integer(4)]).expect_err("unsupported"),
        CallFailure::Unsupported(expected)
    );
}

/// FR-294-AC-4: a handle already cancelled returns
/// `PrepareFailure::Cancelled` and `CallFailure::Cancelled`.
#[trace("TC-778", "FR-294-AC-4")]
#[test]
fn a_cancelled_handle_stops_prepare_and_call() {
    let unit = checked();
    let cancel = Cancel::new();
    let mut run = supplied(SuppliedLimits::default(), cancel.clone());
    cancel.cancel(CancelCause::Requested);
    let entries = selected(&["seven"]);
    assert_eq!(
        Interpreter
            .prepare(unit.package(), &entries, &PrepareLimits::default(), &cancel)
            .err(),
        Some(PrepareFailure::Cancelled(CancelCause::Requested))
    );
    let prepared = Interpreter
        .prepare(
            unit.package(),
            &entries,
            &PrepareLimits::default(),
            &Cancel::new(),
        )
        .expect("prepares");
    let environment = ObjectEnvironment::default();
    let limits = CallLimits {
        session: Default::default(),
    };
    let bounds = crate::route::route_bounds(crate::route::test_limits(), &cancel);
    let mut ctx = crate::route::route_ctx(&bounds, filament_eval::StorageLimits::default());
    let called = prepared.call(PreparedCall {
        entry: entries[0].name().expect("selected call entries are named"),
        arguments: &[],
        environment: &environment,
        limits: &limits,
        ctx: &mut ctx,
        run: &mut run,
        cancel: &cancel,
    });
    assert_eq!(
        called.expect_err("cancelled"),
        CallFailure::Cancelled(CancelCause::Requested)
    );
}

/// A test backend that charges one compile work unit per entry.
struct PerEntry;

impl ExecutionBackend for PerEntry {
    fn backend_kind(&self) -> filament_eval::ExecutionBackendChoice {
        filament_eval::ExecutionBackendChoice::Jit
    }

    type Prepared<'p> = <Interpreter as ExecutionBackend>::Prepared<'p>;

    fn prepare<'p>(
        &self,
        package: &'p CheckedPackage,
        entries: &[EntrySelection],
        limits: &PrepareLimits,
        cancel: &Cancel,
    ) -> Result<Self::Prepared<'p>, PrepareFailure> {
        let mut meter = PrepareMeter::new(limits, cancel);
        for _ in entries {
            meter.charge_node()?;
        }
        Interpreter.prepare(package, entries, limits, cancel)
    }
}

/// FR-294-AC-5: the published defaults, a limit naming
/// `prepare.compile_work_units` at configured value 2 and counter 3, and the
/// interpreter prepared with both fields 0.
#[trace("TC-778", "FR-294-AC-5")]
#[test]
fn prepare_limits_default_and_bound_the_work_units() {
    let defaults = PrepareLimits::default();
    assert_eq!(defaults.compile_work_units, 16_777_216);
    assert_eq!(defaults.code_bytes, 67_108_864);
    let unit = checked();
    let entries = selected(&["lt", "flag", "id"]);
    let bounded = PrepareLimits {
        compile_work_units: 2,
        ..defaults
    };
    let failure = PerEntry
        .prepare(unit.package(), &entries, &bounded, &Cancel::new())
        .expect_err("the third charge exceeds 2");
    match failure {
        PrepareFailure::Limit(limit) => {
            assert_eq!(limit.setting(), Setting::PrepareCompileWorkUnits);
            assert_eq!(limit.configured_bound(), 2);
            assert_eq!(limit.actual(), 3);
        }
        other => panic!("expected Limit, got {other:?}"),
    }
    assert!(PerEntry
        .prepare(unit.package(), &entries, &defaults, &Cancel::new())
        .is_ok());
    let zero = PrepareLimits {
        compile_work_units: 0,
        code_bytes: 0,
    };
    assert!(Interpreter
        .prepare(unit.package(), &entries, &zero, &Cancel::new())
        .is_ok());
}

/// FR-262-AC-1's function, named `tally` because `count` is a keyword of the
/// grammar, and the entries FR-294-AC-7 prepares: one whose
/// first untranslatable construct is a `let`, one a `Decimal`, one an
/// application of `id`, and one with a `let` after that application.
const TRANSLATED: &str = "language \"ix:native\" edition \"1-draft\";\n\
profile v = \"filament.value.complete/v1\";\n\
type Digit = Int[0, 9];\n\
function tally using v(n: Int[0, 1000000]): Integer pure decreases(n) \
{ if n = 0 then 0 else tally(n - 1) + 1 }\n\
function id using v(x: Digit): Digit pure { x }\n\
function with_let using v(a: Digit): Boolean pure { let x = a in x = a }\n\
function with_decimal using v(d: Decimal[-100, 100; 2, 2; exact]): Decimal[-100, 100; 2, 2; exact] \
pure { d }\n\
function with_call using v(a: Digit): Digit pure { id(a) }\n\
function call_then_let using v(a: Digit): Digit pure { id(let x = a in x) }\n";

/// The bytes one generated block holds per translated node.
const BLOCK_BYTES: u64 = 4;

fn translated() -> front_end::CheckedUnit {
    checked_source("translated.native", TRANSLATED)
}

/// What the translator did, in order.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
enum Step {
    ChargedNode,
    TranslatedNode,
    ChargedBlock(u64),
    KeptBlock(u64),
}

/// A test backend that follows "Prepare charges": it walks each selected
/// entry's checked body in node order, charges one work unit before it
/// translates each node and the byte length of each generated block before it
/// keeps the block, and lists the entry unsupported at the first construct it
/// does not translate.
struct Translator {
    /// The function whose application the backend does not implement.
    refuses_operation: Option<filament_exact::NodeKey>,
    /// Charges admitted so far, visible to a second thread.
    observed: Arc<AtomicUsize>,
    /// Wait for a cancel after this many admitted charges.
    pause_at: Option<usize>,
    log: Mutex<Vec<Step>>,
}

impl Translator {
    fn new() -> Self {
        Self {
            refuses_operation: None,
            observed: Arc::new(AtomicUsize::new(0)),
            pause_at: None,
            log: Mutex::new(Vec::new()),
        }
    }

    fn steps(&self) -> Vec<Step> {
        self.log.lock().expect("the log lock").clone()
    }

    /// The first construct, in node order, this backend does not translate.
    fn refusal(
        &self,
        graph: &fsl_semantics::check::SourceCheckedGraph,
        node: filament_checked::CheckedNode<'_>,
    ) -> Option<UntranslatableConstruct> {
        use filament_checked::node::NodeKind;
        if matches!(node.kind(), NodeKind::Let { .. }) {
            return Some(UntranslatableConstruct::ExpressionForm("let".to_owned()));
        }
        if matches!(node.value_type(), filament_exact::ValueType::Decimal(_)) {
            return Some(UntranslatableConstruct::ValueType(Box::new(
                copy_value_type(node.value_type()),
            )));
        }
        if let NodeKind::Call { function, .. } = node.kind() {
            let identity = graph.function_identity_at(*function)?;
            if self.refuses_operation.as_ref() == Some(&identity) {
                return Some(UntranslatableConstruct::Operation(identity));
            }
        }
        None
    }

    /// Record an admitted charge and the work it paid for.
    fn record(&self, step: Step, effect: Step) {
        let mut log = self.log.lock().expect("the log lock");
        log.push(step);
        log.push(effect);
    }
}

impl ExecutionBackend for Translator {
    fn backend_kind(&self) -> filament_eval::ExecutionBackendChoice {
        filament_eval::ExecutionBackendChoice::Jit
    }

    type Prepared<'p> = StubPrepared<'p>;

    fn prepare<'p>(
        &self,
        package: &'p CheckedPackage,
        entries: &[EntrySelection],
        limits: &PrepareLimits,
        cancel: &Cancel,
    ) -> Result<Self::Prepared<'p>, PrepareFailure> {
        let graph = package.checker_record();
        let mut meter = PrepareMeter::new(limits, cancel);
        let mut unsupported = Vec::new();
        for entry in entries {
            let Some(function) = entry.name() else {
                continue;
            };
            let fault =
                |invariant| PrepareFailure::Fault(InternalFault::new("translator", invariant));
            let identity = graph
                .function_identity(&function.render_double_colon())
                .ok_or_else(|| fault("the-entry-is-declared"))?;
            let state = graph
                .checked()
                .functions()
                .function_by_identity(&identity)
                .ok_or_else(|| fault("the-entry-has-a-body"))?;
            let mut nodes = Vec::new();
            let mut pending = vec![state.body()];
            let mut refused = None;
            while let Some(node) = pending.pop() {
                if let Some(construct) = self.refusal(graph, node) {
                    refused = Some((construct, node.location().clone()));
                    break;
                }
                meter.charge_node()?;
                let seen = self.observed.fetch_add(1, Ordering::SeqCst) + 1;
                self.record(Step::ChargedNode, Step::TranslatedNode);
                if self.pause_at == Some(seen) {
                    while cancel.cause().is_none() {
                        std::thread::yield_now();
                    }
                }
                nodes.push(node.id());
                pending.extend(node.children().into_iter().rev());
            }
            if let Some((construct, location)) = refused {
                unsupported.push((
                    entry.clone(),
                    UnsupportedEntry {
                        backend: ExecutionBackendChoice::Jit,
                        cause: UnsupportedCause::Untranslatable {
                            construct,
                            location,
                        },
                    },
                ));
                continue;
            }
            for _ in &nodes {
                meter.charge_block(BLOCK_BYTES)?;
                self.observed.fetch_add(1, Ordering::SeqCst);
                self.record(
                    Step::ChargedBlock(BLOCK_BYTES),
                    Step::KeptBlock(BLOCK_BYTES),
                );
            }
        }
        let inner = Interpreter.prepare(package, entries, limits, cancel)?;
        Ok(StubPrepared {
            interpreted: Rc::new(Cell::new(0)),
            inner,
            unsupported,
        })
    }
}

fn count_nodes(unit: &front_end::CheckedUnit) -> u64 {
    let graph = unit.package().checker_record();
    let identity = graph.function_identity("tally").expect("tally is declared");
    let state = graph
        .checked()
        .functions()
        .function_by_identity(&identity)
        .expect("tally has a body");
    u64::try_from(state.body().body().len()).expect("a node count fits u64")
}

fn only(function: &str) -> Vec<EntrySelection> {
    selected(&[function])
}

/// FR-294-AC-6: a backend that follows "Prepare charges", prepared over
/// FR-262-AC-1's recursive function alone, charges one work unit per checked body node
/// it translates, each before that node, and one block charge per generated
/// block equal to its byte length, each before the block is kept. One below
/// either count it returns `Limit` naming the setting, the bound and the
/// count reached, and no prepared value; at the count it returns `Ok`.
/// Cancelled from a second thread after 3 admitted charges it returns
/// `Cancelled(Requested)` with at most one charge after the cancel.
#[trace("TC-778", "FR-294-AC-6")]
#[test]
fn prepare_charges_per_node_and_per_block_and_polls_the_handle() {
    let unit = translated();
    let nodes = count_nodes(&unit);
    assert!(
        nodes > 3,
        "tally has more than the 3 charges the cancel waits for"
    );
    let total = nodes * BLOCK_BYTES;
    let at_count = PrepareLimits {
        compile_work_units: nodes,
        code_bytes: total,
    };
    let entries = only("tally");

    let exact = Translator::new();
    exact
        .prepare(unit.package(), &entries, &at_count, &Cancel::new())
        .expect("at exactly each count prepare succeeds");
    let steps = exact.steps();
    assert_eq!(steps.len() as u64, 2 * (nodes + nodes));
    for pair in steps.chunks(2) {
        assert!(
            matches!(
                pair,
                [Step::ChargedNode, Step::TranslatedNode]
                    | [
                        Step::ChargedBlock(BLOCK_BYTES),
                        Step::KeptBlock(BLOCK_BYTES)
                    ]
            ),
            "a charge precedes its node or block: {pair:?}"
        );
    }
    assert_eq!(
        steps.iter().filter(|s| **s == Step::TranslatedNode).count() as u64,
        nodes
    );
    assert_eq!(
        steps
            .iter()
            .filter(|s| matches!(s, Step::KeptBlock(_)))
            .count() as u64,
        nodes
    );

    let below_nodes = Translator::new();
    let failure = below_nodes
        .prepare(
            unit.package(),
            &entries,
            &PrepareLimits {
                compile_work_units: nodes - 1,
                ..at_count
            },
            &Cancel::new(),
        )
        .err()
        .expect("one below the node count stops with no prepared value");
    match failure {
        PrepareFailure::Limit(limit) => {
            assert_eq!(limit.setting(), Setting::PrepareCompileWorkUnits);
            assert_eq!(limit.configured_bound(), nodes - 1);
            assert_eq!(limit.actual(), u128::from(nodes));
        }
        other => panic!("expected the node limit, got {other:?}"),
    }
    assert_eq!(
        below_nodes
            .steps()
            .iter()
            .filter(|s| **s == Step::TranslatedNode)
            .count() as u64,
        nodes - 1,
        "the refused charge translated nothing"
    );

    let below_bytes = Translator::new();
    let failure = below_bytes
        .prepare(
            unit.package(),
            &entries,
            &PrepareLimits {
                code_bytes: total - 1,
                ..at_count
            },
            &Cancel::new(),
        )
        .err()
        .expect("one below the byte total stops with no prepared value");
    match failure {
        PrepareFailure::Limit(limit) => {
            assert_eq!(limit.setting(), Setting::PrepareCodeBytes);
            assert_eq!(limit.configured_bound(), total - 1);
            assert_eq!(limit.actual(), u128::from(total));
        }
        other => panic!("expected the byte limit, got {other:?}"),
    }

    let mut paused = Translator::new();
    paused.pause_at = Some(3);
    let cancel = Cancel::new();
    let result = std::thread::scope(|scope| {
        let worker = scope.spawn(|| {
            paused
                .prepare(unit.package(), &entries, &at_count, &cancel)
                .err()
        });
        while paused.observed.load(Ordering::SeqCst) < 3 {
            std::thread::yield_now();
        }
        cancel.cancel(CancelCause::Requested);
        worker.join().expect("the worker finishes")
    });
    assert_eq!(
        result,
        Some(PrepareFailure::Cancelled(CancelCause::Requested))
    );
    assert!(paused.observed.load(Ordering::SeqCst) <= 4);
}

/// FR-294-AC-7: a backend standing in for `jit` that does not translate
/// `let`, has no representation for `Decimal` and does not implement an
/// application of `id`, prepared over four entries, lists the first
/// untranslatable construct of each, in node order, with that construct's own
/// location; the entry with a `let` after the application names the
/// application.
#[trace("TC-778", "FR-294-AC-7")]
#[test]
fn the_first_untranslatable_construct_of_each_entry_is_named() {
    let unit = translated();
    let graph = unit.package().checker_record();
    let operation = graph.function_identity("id").expect("id is declared");
    let mut jit = Translator::new();
    jit.refuses_operation = Some(operation.clone());
    let entries = selected(&["with_let", "with_decimal", "with_call", "call_then_let"]);
    let prepared = jit
        .prepare(
            unit.package(),
            &entries,
            &PrepareLimits::default(),
            &Cancel::new(),
        )
        .expect("an unsupported entry does not fail prepare");
    let listed = prepared.unsupported();
    assert_eq!(listed.len(), 4);
    let decimal = graph
        .checked()
        .functions()
        .function_by_identity(
            &graph
                .function_identity("with_decimal")
                .expect("with_decimal"),
        )
        .expect("with_decimal has a body")
        .body()
        .value_type();
    let decimal = copy_value_type(decimal);
    let expected = [
        UntranslatableConstruct::ExpressionForm("let".to_owned()),
        UntranslatableConstruct::ValueType(Box::new(decimal)),
        UntranslatableConstruct::Operation(operation.clone()),
        UntranslatableConstruct::Operation(operation),
    ];
    let mut locations = Vec::new();
    for ((entry, unsupported), (selected_entry, construct)) in
        listed.iter().zip(entries.iter().zip(expected))
    {
        assert_eq!(entry, selected_entry);
        assert_eq!(unsupported.backend, ExecutionBackendChoice::Jit);
        let UnsupportedCause::Untranslatable {
            construct: named,
            location,
        } = &unsupported.cause
        else {
            panic!("expected Untranslatable, got {unsupported:?}");
        };
        assert_eq!(*named, construct);
        locations.push(location.clone());
    }
    // Each location is that construct's own: the `with_call` and `call_then_let`
    // applications sit in different bodies, so no two entries share one.
    for (index, location) in locations.iter().enumerate() {
        assert!(
            locations[index + 1..].iter().all(|other| other != location),
            "entry {index} shares its location"
        );
    }
    let payload = listed[2].1.payload();
    assert_eq!(payload.construct, Some("operation"));
    assert_eq!(payload.location, Some(&locations[2]));
}

/// FR-279, FR-255: the caller's `prepare` limits on the `Call` reach the
/// supplied backend through the spine.
#[trace("TC-760", "FR-279-AC-4")]
#[test]
fn the_calls_prepare_limits_reach_the_supplied_backend() {
    let unit = translated();
    let nodes = count_nodes(&unit);
    let jit = Translator::new();
    let backends = SuppliedBackends {
        aot: None,
        jit: Some(&jit),
    };
    let spine = |prepare: PrepareLimits| {
        let mut call = Call::new(
            "tally".to_owned(),
            vec![CallArgument {
                parameter: "n".to_owned(),
                value: integer(3),
            }],
            crate::route::test_limits(),
            Default::default(),
        );
        call.backend = ExecutionBackendChoice::Jit;
        run::<fsl_package::UseEmissionBudget>(crate::RunRequest {
            integer_division: None,
            profile_catalog: None,
            execution: Some(crate::backends::ExecutionSupply {
                backends: &backends,
                prepare: &prepare,
            }),
            ..crate::RunRequest::new(
                crate::CompileUnit {
                    source: SourceIdentity::new("agent-ix", "execution-seam"),
                    package_name: "fixture".to_owned(),
                    path: "translated.native",
                    bytes: TRANSLATED.as_bytes(),
                },
                &fsl_semantics::model::intake::ModelPackageInput::new(),
                &DependencyInput::default(),
                SpineLimits::default(),
                &call,
                &ObjectEnvironment::default(),
                &Cancel::new(),
            )
        })
        .map(|execution| execution.outcome)
    };
    let refusal = spine(PrepareLimits {
        compile_work_units: nodes - 1,
        ..PrepareLimits::default()
    })
    .expect_err("one node below the count refuses");
    match *refusal {
        RunRefusal::PrepareLimit(reached) => {
            assert_eq!(reached.setting, PrepareSetting::CompileWorkUnits);
            assert_eq!(reached.bound, nodes - 1);
            assert_eq!(reached.actual, nodes);
        }
        other => panic!("expected PrepareLimit, got {other:?}"),
    }
    let refusal = spine(PrepareLimits {
        code_bytes: nodes * BLOCK_BYTES - 1,
        ..PrepareLimits::default()
    })
    .expect_err("one byte below the total refuses");
    assert!(matches!(
        *refusal,
        RunRefusal::PrepareLimit(PrepareLimitReached {
            setting: PrepareSetting::CodeBytes,
            ..
        })
    ));
    let completed = spine(PrepareLimits {
        compile_work_units: nodes,
        code_bytes: nodes * BLOCK_BYTES,
    })
    .expect("at the counts the call completes");
    assert!(
        matches!(completed, CallOutcome::Completed(CallValue::Integer(ref v)) if integer_text(v) == "3"),
        "{completed:?}"
    );
}

/// FR-090-AC-27: execution retains its family source for the supplied output owner
/// to project, preserving that owner's original projection denial.
#[trace("FR-090-AC-27", "FSpec-FR-461-AC-17")]
#[test]
fn run_with_backends_projects_fields_and_preserves_the_output_owners_denial() {
    let backend = RunFieldBackend;
    let backends = SuppliedBackends {
        aot: None,
        jit: Some(&backend),
    };
    let run = || {
        let mut call = Call::new(
            "id".to_owned(),
            vec![CallArgument {
                parameter: "x".to_owned(),
                value: integer(7),
            }],
            crate::route::test_limits(),
            Default::default(),
        );
        call.backend = ExecutionBackendChoice::Jit;
        run::<fsl_package::UseEmissionBudget>(crate::RunRequest {
            integer_division: None,
            profile_catalog: None,
            execution: Some(crate::backends::ExecutionSupply {
                backends: &backends,
                prepare: &PrepareLimits::default(),
            }),
            ..crate::RunRequest::new(
                crate::CompileUnit {
                    source: SourceIdentity::new("agent-ix", "execution-seam"),
                    package_name: "fixture".to_owned(),
                    path: "spine-run.native",
                    bytes: FIXTURE.as_bytes(),
                },
                &fsl_semantics::model::intake::ModelPackageInput::new(),
                &DependencyInput::default(),
                SpineLimits::default(),
                &call,
                &ObjectEnvironment::default(),
                &Cancel::new(),
            )
        })
        .map(|execution| execution.outcome)
    };

    let funded = run().expect("the call completes with the family incomplete");
    let CallOutcome::FamilyIncomplete(mut funded) = funded else {
        panic!("expected the original family incomplete, got {funded:?}");
    };
    assert_eq!(funded.code, "incomplete_population");
    assert_eq!(funded.cause, "missing-required-artifact");
    assert!(matches!(
        funded.fields,
        fsl_foundation::semantic_incomplete::IncompleteFields::Unprojected
    ));
    let bounds = crate::route::test_bounds();
    let storage = filament_exact::StorageBudget::new(
        filament_exact::StorageClass::Builder,
        crate::route::DEFAULT_BUILDER_BYTES,
    );
    funded
        .project_fields(&bounds, &storage, &mut |_| Ok::<_, ()>(()))
        .expect("the actual output owner funds projection");
    assert_eq!(
        funded
            .projected_fields()
            .unwrap()
            .unwrap()
            .iter()
            .collect::<Vec<_>>(),
        [("member", "sender")]
    );
    assert_eq!(funded.occurrence_index, None);
    assert!(funded
        .projected_fields()
        .unwrap()
        .unwrap()
        .iter()
        .any(|(_, value)| !value.is_empty()));

    let exhausted = run().expect("the family source stays available until projection");
    let CallOutcome::FamilyIncomplete(mut exhausted) = exhausted else {
        panic!("the original source remains available until projection");
    };
    let denied = filament_exact::StorageBudget::new(
        filament_exact::StorageClass::Builder,
        1,
    );
    let result = exhausted.project_fields(&bounds, &denied, &mut |_| Ok::<_, ()>(()));
    assert!(matches!(
        result,
        Err(fsl_foundation::semantic_incomplete::IncompleteProjectionFailure::Projection(
            filament_semantic_value::catalog::projection::ProjectionError::Stopped(
                filament_exact::Stop::Physical(
                    filament_exact::PhysicalStop::WorkspaceLimit { .. }
                )
            )
        ))
    ));
    assert!(matches!(
        exhausted.fields,
        fsl_foundation::semantic_incomplete::IncompleteFields::Unprojected
    ));
}
/// FR-294-AC-2: the control for the `compile_fail` doctests in
/// `fsl_eval::execution`: a checked package, the only input `prepare`
/// admits, prepares.
#[trace("TC-778", "FR-294-AC-2")]
#[test]
fn prepare_admits_a_checked_package() {
    let unit = checked();
    assert!(Interpreter
        .prepare(
            unit.package(),
            &selected(&["seven"]),
            &PrepareLimits::default(),
            &Cancel::new(),
        )
        .is_ok());
}

/// FR-296-AC-1: a request that names no other backend runs `seven` on the
/// interpreter and completes with 7, through `execute` and through the spine.
#[trace("TC-781", "FR-296-AC-1")]
#[test]
fn the_interpreter_runs_seven_by_default() {
    let bounds = crate::route::test_bounds();
    let exec = crate::route::route_exec(&bounds);
    let mut ctx = crate::route::route_ctx(&bounds, filament_eval::StorageLimits::default());
    let cancel = Cancel::new();
    let unit = checked();
    let result = fsl_eval::execution::execute(
        unit.package(),
        &request("seven", vec![], ExecutionBackendChoice::Interpreter),
        &SuppliedBackends::default(),
        &limits(),
        &mut ctx,
        &mut supplied(SuppliedLimits::default(), cancel.clone()),
        &cancel,
    )
    .map(|executed| executed.evaluation);
    seven_is_7(&result);
    let call = Call::new(
        "seven".to_owned(),
        vec![],
        crate::route::test_limits(),
        Default::default(),
    );
    assert_eq!(call.backend, ExecutionBackendChoice::Interpreter);
    let outcome = run::<fsl_package::UseEmissionBudget>(crate::RunRequest::new(
        crate::CompileUnit {
            source: SourceIdentity::new("agent-ix", "execution-seam"),
            package_name: "fixture".to_owned(),
            path: "spine-run.native",
            bytes: FIXTURE.as_bytes(),
        },
        &fsl_semantics::model::intake::ModelPackageInput::new(),
        &DependencyInput::default(),
        SpineLimits::default(),
        &call,
        &ObjectEnvironment::default(),
        &Cancel::new(),
    ))
    .map(|execution| execution.outcome)
    .expect("completes");
    assert!(
        matches!(outcome, CallOutcome::Completed(CallValue::Integer(ref v)) if integer_text(v) == "7"),
        "{outcome:?}"
    );
}

/// FR-296-AC-2: choosing `jit` with `SuppliedBackends::default()` returns
/// `Unsupported` `NotSupplied`, category unsupported (exit 21); the spine
/// refuses before any stage with `unimplemented_capability`.
#[trace("TC-769", "FR-285-AC-6")]
#[trace("TC-781", "FR-296-AC-2")]
#[test]
fn an_unsupplied_backend_refuses_as_unsupported() {
    let bounds = crate::route::test_bounds();
    let exec = crate::route::route_exec(&bounds);
    let mut ctx = crate::route::route_ctx(&bounds, filament_eval::StorageLimits::default());
    let cancel = Cancel::new();
    let unit = checked();
    let failure = fsl_eval::execution::execute(
        unit.package(),
        &request("seven", vec![], ExecutionBackendChoice::Jit),
        &SuppliedBackends::default(),
        &limits(),
        &mut ctx,
        &mut supplied(SuppliedLimits::default(), cancel.clone()),
        &cancel,
    )
    .expect_err("jit is not supplied");
    let expected = UnsupportedEntry {
        backend: ExecutionBackendChoice::Jit,
        cause: UnsupportedCause::NotSupplied,
    };
    assert_eq!(failure, CallFailure::Unsupported(copy_unsupported_entry(&expected)));
    assert_eq!(failure.category(), Category::Unsupported);
    assert_eq!(failure.category().exit_code(), 21);

    // No stage runs: empty bytes would refuse at the source stage.
    let mut call = Call::new(
        "seven".to_owned(),
        vec![],
        crate::route::test_limits(),
        Default::default(),
    );
    call.backend = ExecutionBackendChoice::Jit;
    let refusal = run::<fsl_package::UseEmissionBudget>(crate::RunRequest::new(
        crate::CompileUnit {
            source: SourceIdentity::new("agent-ix", "execution-seam"),
            package_name: "fixture".to_owned(),
            path: "spine-run.native",
            bytes: b"",
        },
        &fsl_semantics::model::intake::ModelPackageInput::new(),
        &DependencyInput::default(),
        SpineLimits::default(),
        &call,
        &ObjectEnvironment::default(),
        &Cancel::new(),
    ))
    .expect_err("refuses");
    assert!(matches!(*refusal, RunRefusal::Unsupported(ref entry) if *entry == expected));
    assert_eq!(refusal.code(), Code::UnimplementedCapability);
    assert_eq!(refusal.category(), Category::Unsupported);
}

/// FR-296-AC-3: a `jit` stand-in that lists one entry unsupported makes
/// `execute` return that `UnsupportedEntry`, exit 21, with the interpreter
/// never called.
#[trace("TC-769", "FR-285-AC-6")]
#[trace("TC-781", "FR-296-AC-3")]
#[test]
fn an_entry_the_chosen_backend_lists_unsupported_is_returned() {
    let bounds = crate::route::test_bounds();
    let exec = crate::route::route_exec(&bounds);
    let mut ctx = crate::route::route_ctx(&bounds, filament_eval::StorageLimits::default());
    let cancel = Cancel::new();
    let unit = checked();
    let cause = UnsupportedCause::Untranslatable {
        construct: UntranslatableConstruct::ExpressionForm("let".to_owned()),
        location: location(),
    };
    let mut jit = Stub::new();
    jit.unsupported = vec![(name("seven"), copy_unsupported_cause(&cause))];
    let backends = SuppliedBackends {
        aot: None,
        jit: Some(&jit),
    };
    let failure = fsl_eval::execution::execute(
        unit.package(),
        &request("seven", vec![], ExecutionBackendChoice::Jit),
        &backends,
        &limits(),
        &mut ctx,
            &mut supplied(SuppliedLimits::default(), cancel.clone()),
        &cancel,
    )
    .expect_err("seven is unsupported on the stand-in");
    let expected = UnsupportedEntry {
        backend: ExecutionBackendChoice::Jit,
        cause,
    };
    assert_eq!(failure, CallFailure::Unsupported(expected));
    assert_eq!(failure.category().exit_code(), 21);
    assert_eq!(jit.interpreted.get(), 0);
}

/// FR-296-AC-4: `ExecutionBackendChoice::default()` is `Interpreter`, and a
/// call built without a choice carries it.
#[trace("TC-781", "FR-296-AC-4")]
#[test]
fn the_default_backend_choice_is_the_interpreter() {
    assert_eq!(
        ExecutionBackendChoice::default(),
        ExecutionBackendChoice::Interpreter
    );
    let call = Call::new(
        "seven".to_owned(),
        vec![],
        crate::route::test_limits(),
        Default::default(),
    );
    assert_eq!(call.backend, ExecutionBackendChoice::default());
}

/// FR-296-AC-4: a `jit` stand-in passed as `SuppliedBackends { jit: Some(..) }`
/// through the blanket implementation runs `seven` when `jit` is chosen and
/// is the only backend whose `prepare` is called.
#[trace("TC-781", "FR-296-AC-4")]
#[test]
fn only_the_chosen_supplied_backend_prepares() {
    let bounds = crate::route::test_bounds();
    let exec = crate::route::route_exec(&bounds);
    let mut ctx = crate::route::route_ctx(&bounds, filament_eval::StorageLimits::default());
    let cancel = Cancel::new();
    let unit = checked();
    let jit = Stub::new();
    let mut aot = Stub::new();
    aot.kind = ExecutionBackendChoice::Aot;
    let backends = SuppliedBackends {
        aot: Some(&aot),
        jit: Some(&jit),
    };
    let result = fsl_eval::execution::execute(
        unit.package(),
        &request("seven", vec![], ExecutionBackendChoice::Jit),
        &backends,
        &limits(),
        &mut ctx,
        &mut supplied(SuppliedLimits::default(), cancel.clone()),
        &cancel,
    )
    .map(|executed| executed.evaluation);
    seven_is_7(&result);
    assert_eq!((jit.prepared.get(), aot.prepared.get()), (1, 0));

    // The spine passes the same choice and backends.
    let mut call = Call::new(
        "seven".to_owned(),
        vec![],
        crate::route::test_limits(),
        Default::default(),
    );
    call.backend = ExecutionBackendChoice::Jit;
    let outcome = run::<fsl_package::UseEmissionBudget>(crate::RunRequest {
        integer_division: None,
        profile_catalog: None,
        execution: Some(crate::backends::ExecutionSupply {
            backends: &backends,
            prepare: &PrepareLimits::default(),
        }),
        ..crate::RunRequest::new(
            crate::CompileUnit {
                source: SourceIdentity::new("agent-ix", "execution-seam"),
                package_name: "fixture".to_owned(),
                path: "spine-run.native",
                bytes: FIXTURE.as_bytes(),
            },
            &fsl_semantics::model::intake::ModelPackageInput::new(),
            &DependencyInput::default(),
            SpineLimits::default(),
            &call,
            &ObjectEnvironment::default(),
            &Cancel::new(),
        )
    })
    .map(|execution| execution.outcome)
    .expect("completes on the stand-in");
    assert!(
        matches!(outcome, CallOutcome::Completed(CallValue::Integer(ref v)) if integer_text(v) == "7")
    );
    assert_eq!((jit.prepared.get(), aot.prepared.get()), (2, 0));
}

#[trace("FR-296-AC-6", "FR-279-AC-7")]
#[test]
fn mismatched_implementation_kind_refuses_before_prepare() {
    let bounds = crate::route::test_bounds();
    let exec = crate::route::route_exec(&bounds);
    let mut ctx = crate::route::route_ctx(&bounds, filament_eval::StorageLimits::default());
    let cancel = Cancel::new();
    let unit = checked();
    let mut misplaced = Stub::new();
    misplaced.kind = ExecutionBackendChoice::Interpreter;
    let backends = SuppliedBackends {
        aot: Some(&misplaced),
        jit: Some(&misplaced),
    };
    for backend in [ExecutionBackendChoice::Jit, ExecutionBackendChoice::Aot] {
        let failure = fsl_eval::execution::execute(
            unit.package(),
            &request("seven", vec![], backend),
            &backends,
            &limits(),
            &mut ctx,
        &mut supplied(SuppliedLimits::default(), cancel.clone()),
            &cancel,
        )
        .expect_err("mismatched kind cannot dispatch");
        assert!(
            matches!(failure, CallFailure::Unsupported(UnsupportedEntry { backend: actual, cause: UnsupportedCause::NotSupplied }) if actual == backend)
        );
    }
    assert_eq!(misplaced.prepared.get(), 0);
    assert_eq!(misplaced.interpreted.get(), 0);
}
