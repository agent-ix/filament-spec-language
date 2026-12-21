// SPDX-License-Identifier: AGPL-3.0-or-later
//! Shared execution-contract assertions for every linked execution backend.

use super::{compile_sources_with_models, PARITY_VALUES};
use filament_eval::{
    CallFailure, ExecutionBackendChoice, FamilyOutcome, SessionLimits, StorageLimits,
    UnsupportedCause,
};
use filament_exact::{Cancel, CancelCause, Integer, LimitKind, Outcome, Stop, Value, ValueLimits};
use filament_semantic_value::supplied_stop::{SuppliedLimits, SuppliedRun};
use fsl_eval::execution::{
    execute, EntrySelection, ExecuteLimits, ExecuteRequest, ExecuteSelection, Executed,
    PrepareFailure, PrepareLimits, SuppliedBackend, SuppliedBackends,
};
use fsl_foundation::QualifiedName;
use fsl_package::CheckedPackage;
use fsl_replay_spine::route::{route_bounds, route_ctx};
use fsl_semantics::model::object_environment::ObjectEnvironment;

const SOURCE: &[u8] = br#"language "ix:native" edition "1-draft";
profile v = "filament.value.complete/v1";
record Pair { x: Integer; }
type Total = Int[0, 9];
function seven using v(): Integer pure { 7 }
function flag using v(): Boolean pure { true }
function increment using v(x: Int[0, 9]): Integer pure { x + 1 }
function nested using v(x: Int[0, 9]): Integer pure { increment(x) + 1 }
function field using v(): Integer pure { let r = Pair{x: 7} in r.x }
function collection using v(): Integer pure { let s: Sequence<Int[0, 3]>[3, 3] = sequence[1, 2, 3] in sum<Total>(x in s: x) }
"#;

fn name(text: &str) -> QualifiedName {
    let cancel = Cancel::new();
    let bounds = route_bounds(PARITY_VALUES, &cancel);
    let ctx = route_ctx(&bounds, StorageLimits::default());
    QualifiedName::unqualified(text, ctx.bounds(), ctx.builder())
        .expect("contract fixture identifier")
}

fn checked_scalar() -> fsl_replay::spine::CheckedUnit {
    use fsl_replay::spine::{
        check, parse, select, DependencyInput, ParseRequest, SpineLimits, UnitCheckOptions,
    };
    let cancel = Cancel::new();
    let bounds = route_bounds(PARITY_VALUES, &cancel);
    let ctx = route_ctx(&bounds, StorageLimits::default());
    let source = fsl_foundation::SourceIdentity::new("backend-contract", "scalar");
    let parsed = parse(
        &ParseRequest {
            source: &source,
            path: "backend-contract.native",
            bytes: SOURCE,
        },
        Default::default(),
        &cancel,
    )
    .expect("scalar fixture parses")
    .into_value();
    let models = select(
        &parsed,
        &fsl_semantics::model::intake::ModelPackageInput::new(),
        Default::default(),
        ctx.bounds(),
        ctx.builder(),
    )
    .expect("scalar fixture selects")
    .into_value();
    check(
        &parsed,
        UnitCheckOptions::new(
            "backend-contract".into(),
            &models,
            &DependencyInput::default(),
            SpineLimits::default(),
            ctx.bounds(),
            ctx.builder(),
        ),
    )
    .expect("scalar fixture checks")
    .into_value()
}

fn supplied(choice: ExecutionBackendChoice, backend: &dyn SuppliedBackend) -> SuppliedBackends<'_> {
    match choice {
        ExecutionBackendChoice::Interpreter => SuppliedBackends::default(),
        ExecutionBackendChoice::Jit => SuppliedBackends {
            jit: Some(backend),
            aot: None,
        },
        ExecutionBackendChoice::Aot => SuppliedBackends {
            jit: None,
            aot: Some(backend),
        },
    }
}

fn call(
    package: &CheckedPackage,
    choice: ExecutionBackendChoice,
    backend: &dyn SuppliedBackend,
    function: &str,
    arguments: Vec<Value>,
    accounting: ValueLimits,
    session: SessionLimits,
) -> Result<Executed, CallFailure> {
    let cancel = Cancel::new();
    let bounds = route_bounds(accounting, &cancel);
    let mut ctx = route_ctx(&bounds, StorageLimits::default());
    let mut run = SuppliedRun::new(
        SuppliedLimits::default(),
        bounds.clone(),
        ctx.builder().clone(),
    )
    .map_err(CallFailure::Supplied)?;
    execute(
        package,
        &ExecuteRequest {
            backend: choice,
            selection: ExecuteSelection::Function {
                name: name(function),
                arguments,
                environment: ObjectEnvironment::default(),
            },
        },
        &supplied(choice, backend),
        &ExecuteLimits {
            prepare: PrepareLimits::default(),
            session,
        },
        &mut ctx,
        &mut run,
        &cancel,
    )
}

/// Fixed scalar answers, nested-call accounting and actual execution identity.
/// An unsupported or faulty implementation cannot pass by declining every case.
pub fn scalar(choice: ExecutionBackendChoice, backend: &dyn SuppliedBackend) {
    let checked = checked_scalar();
    for (function, arguments, expected) in [
        ("seven", vec![], Value::Integer(Integer::from(7_i64))),
        ("flag", vec![], Value::Boolean(true)),
        ("field", vec![], Value::Integer(Integer::from(7_i64))),
        ("collection", vec![], Value::Integer(Integer::from(6_i64))),
        (
            "increment",
            vec![Value::Integer(Integer::from(4_i64))],
            Value::Integer(Integer::from(5_i64)),
        ),
        (
            "nested",
            vec![Value::Integer(Integer::from(0_i64))],
            Value::Integer(Integer::from(2_i64)),
        ),
    ] {
        let result = call(
            checked.package(),
            choice,
            backend,
            function,
            arguments,
            PARITY_VALUES,
            SessionLimits::default(),
        )
        .expect("required common scalar executes");
        assert_eq!(result.backend, choice);
        match (result.evaluation.outcome, expected) {
            (
                FamilyOutcome::Evaluated(Outcome::Completed(Value::Integer(actual))),
                Value::Integer(expected),
            ) => assert_eq!(actual, expected, "fixed answer for {function}"),
            (
                FamilyOutcome::Evaluated(Outcome::Completed(Value::Boolean(actual))),
                Value::Boolean(expected),
            ) => assert_eq!(actual, expected, "fixed answer for {function}"),
            (actual, _) => panic!("fixed scalar answer for {function}: {actual:?}"),
        }
    }
}

/// Before-operation cancellation, real zero bounds, and unsupported selection.
pub fn operational(choice: ExecutionBackendChoice, backend: &dyn SuppliedBackend) {
    let checked = checked_scalar();
    let package = checked.package();
    let cancelled = Cancel::new();
    cancelled.cancel(CancelCause::Requested);
    let entries = [EntrySelection::function(name("seven"))];
    prepare_bounds(package, choice, backend, &entries);
    assert!(matches!(
        backend.prepare_entries(package, &entries, &PrepareLimits::default(), &cancelled),
        Err(PrepareFailure::Cancelled(CancelCause::Requested))
    ));
    let prepared = backend
        .prepare_entries(package, &entries, &PrepareLimits::default(), &Cancel::new())
        .expect("backend prepares");
    let cancelled_bounds = route_bounds(PARITY_VALUES, &cancelled);
    let mut cancelled_ctx = route_ctx(&cancelled_bounds, StorageLimits::default());
    let mut run = SuppliedRun::new(
        SuppliedLimits::default(),
        cancelled_bounds.clone(),
        cancelled_ctx.builder().clone(),
    )
    .expect("contract run");
    let cancelled_call = prepared.call(fsl_eval::execution::PreparedCall {
        entry: &name("seven"),
        arguments: &[],
        environment: &ObjectEnvironment::default(),
        limits: &fsl_eval::execution::CallLimits {
            session: SessionLimits::default(),
        },
        ctx: &mut cancelled_ctx,
        run: &mut run,
        cancel: &cancelled,
    });
    assert!(matches!(
        cancelled_call,
        Err(CallFailure::Cancelled(CancelCause::Requested))
    ));
    let mut accounting = PARITY_VALUES;
    accounting.integer_bits = 0;
    let bounded = call(
        package,
        choice,
        backend,
        "seven",
        vec![],
        accounting,
        SessionLimits::default(),
    )
    .expect("bound stop is an evaluation");
    assert!(
        matches!(
            bounded.evaluation.outcome,
            FamilyOutcome::Evaluated(Outcome::Stopped(Stop::ValueLimit {
                limit: LimitKind::IntegerBits,
                bound: 0,
                ..
            }))
        ),
        "{:?}",
        bounded.evaluation.outcome
    );
    let live = call(
        package,
        choice,
        backend,
        "seven",
        vec![],
        PARITY_VALUES,
        SessionLimits {
            live_occurrences: 0,
            held: 0,
            held_frames: 0,
        },
    )
    .expect("live bound stop is an evaluation");
    assert!(
        matches!(
            live.evaluation.outcome,
            FamilyOutcome::Evaluated(Outcome::Stopped(Stop::ValueLimit {
                limit: LimitKind::LiveOccurrences,
                bound: 0,
                ..
            }))
        ),
        "{:?}",
        live.evaluation.outcome
    );
    nested_bounds(package, choice, backend);
    let missing_cancel = Cancel::new();
    let missing_bounds = route_bounds(PARITY_VALUES, &missing_cancel);
    let mut missing_ctx = route_ctx(&missing_bounds, StorageLimits::default());
    let mut missing_run = SuppliedRun::new(
        SuppliedLimits::default(),
        missing_bounds.clone(),
        missing_ctx.builder().clone(),
    )
    .expect("contract run");
    let missing = execute(
        package,
        &ExecuteRequest {
            backend: ExecutionBackendChoice::Aot,
            selection: ExecuteSelection::Function {
                name: name("seven"),
                arguments: vec![],
                environment: ObjectEnvironment::default(),
            },
        },
        &SuppliedBackends::default(),
        &ExecuteLimits {
            prepare: PrepareLimits::default(),
            session: SessionLimits::default(),
        },
        &mut missing_ctx,
        &mut missing_run,
        &missing_cancel,
    );
    assert!(
        matches!(missing, Err(CallFailure::Unsupported(ref entry)) if entry.backend == ExecutionBackendChoice::Aot && entry.cause == UnsupportedCause::NotSupplied)
    );
}

fn prepare_bounds(
    package: &CheckedPackage,
    choice: ExecutionBackendChoice,
    backend: &dyn SuppliedBackend,
    entries: &[EntrySelection],
) {
    for (limits, setting) in [
        (
            PrepareLimits {
                compile_work_units: 0,
                ..PrepareLimits::default()
            },
            fsl_foundation::Setting::PrepareCompileWorkUnits,
        ),
        (
            PrepareLimits {
                code_bytes: 0,
                ..PrepareLimits::default()
            },
            fsl_foundation::Setting::PrepareCodeBytes,
        ),
    ] {
        let result = backend.prepare_entries(package, entries, &limits, &Cancel::new());
        if choice == ExecutionBackendChoice::Interpreter {
            assert!(result.is_ok(), "the interpreter translates nothing");
        } else {
            assert!(
                matches!(result, Err(PrepareFailure::Limit(ref reached)) if reached.setting() == setting && reached.configured_bound() == 0)
            );
        }
    }
}

fn nested_bounds(
    package: &CheckedPackage,
    choice: ExecutionBackendChoice,
    backend: &dyn SuppliedBackend,
) {
    let arguments = || vec![Value::Integer(Integer::from(0_i64))];
    let under = call(
        package,
        choice,
        backend,
        "nested",
        arguments(),
        PARITY_VALUES,
        SessionLimits {
            live_occurrences: 3,
            held: 0,
            held_frames: 0,
        },
    )
    .expect("nested bound gives an evaluation");
    assert!(matches!(
        under.evaluation.outcome,
        FamilyOutcome::Evaluated(Outcome::Stopped(Stop::ValueLimit {
            limit: LimitKind::LiveOccurrences,
            bound: 3,
            ..
        }))
    ));
    let exact = call(
        package,
        choice,
        backend,
        "nested",
        arguments(),
        PARITY_VALUES,
        SessionLimits {
            live_occurrences: 4,
            held: 0,
            held_frames: 0,
        },
    )
    .expect("exact nested bound completes");
    assert!(
        matches!(exact.evaluation.outcome, FamilyOutcome::Evaluated(Outcome::Completed(Value::Integer(ref value))) if *value == Integer::from(2_i64))
    );
}

/// A common state clause executes; an object read either executes or is typed unsupported.
pub fn model(choice: ExecutionBackendChoice, backend: &dyn SuppliedBackend) {
    let source = br#"language "ix:native" edition "1-draft";
profile v = "filament.model.complete/v1";
model M = "acme/orders";
invariant Always using v on M::Widget at current { true }
invariant Code using v on M::Widget at current { self.code = 7 }
"#;
    let compiled = compile_sources_with_models(
        &[("backend-model.native".into(), source.to_vec())],
        &[include_bytes!("../../../tests/fixtures/spine-model.semantic-ir.json").to_vec()],
        &Cancel::new(),
    )
    .expect("model fixture checks");
    let package = compiled.checked.package();
    for (clause, reads_object) in [("Always", false), ("Code", true)] {
        let cancel = Cancel::new();
        let bounds = route_bounds(PARITY_VALUES, &cancel);
        let mut ctx = route_ctx(&bounds, StorageLimits::default());
        let mut run = SuppliedRun::new(
            SuppliedLimits::default(),
            bounds.clone(),
            ctx.builder().clone(),
        )
        .expect("contract run");
        let result = execute(
            package,
            &ExecuteRequest {
                backend: choice,
                selection: ExecuteSelection::Clause {
                    clause: name(clause),
                    input: model_input(package, clause),
                },
            },
            &supplied(choice, backend),
            &ExecuteLimits {
                prepare: PrepareLimits::default(),
                session: SessionLimits::default(),
            },
            &mut ctx,
            &mut run,
            &cancel,
        );
        match result {
            Err(CallFailure::Unsupported(entry))
                if reads_object && choice == ExecutionBackendChoice::Jit =>
            {
                assert_eq!(entry.backend, choice);
                let UnsupportedCause::Untranslatable {
                    construct: filament_eval::UntranslatableConstruct::ExpressionForm(form),
                    location,
                } = entry.cause
                else {
                    panic!("an object read names its untranslatable checked form");
                };
                assert_eq!(form, "deref");
                assert!(
                    matches!(location.origin, filament_semantic_value::location::ExpressionOwner::StateClause { ref clause, .. } if clause == "Code")
                );
                assert_eq!(location.path(), vec![0]);
            }
            Ok(executed) => {
                assert_eq!(executed.backend, choice);
                assert!(matches!(
                    executed.evaluation.outcome,
                    FamilyOutcome::Evaluated(Outcome::Completed(Value::Boolean(true)))
                ));
            }
            Err(failure) => panic!("required common model clause executes: {failure:?}"),
        }
    }
}

fn model_input(
    package: &CheckedPackage,
    clause_name: &str,
) -> fsl_semantics::model::observation::AdmittedObservations {
    use filament_exact::{FieldValue, NodeKey, ObjectId, ObjectReference, UniverseId};
    use filament_semantic_value::object_closure::ObjectClosure;
    use fsl_semantics::model::observation::{
        AdmittedObservations, DocumentRef, Observation, SelfKind,
    };
    let clause = package
        .checked()
        .state_clause(clause_name)
        .expect("checked clause");
    let cancel = Cancel::new();
    let bounds = route_bounds(PARITY_VALUES, &cancel);
    let ctx = route_ctx(&bounds, StorageLimits::default());
    let storage = ctx.builder();
    let node = NodeKey::construct(
        "backend-contract".to_owned(),
        vec![filament_exact::PathSegment::Text("root".into())],
        1,
        ctx.bounds(),
        storage,
    )
    .expect("universe key");
    let universe = UniverseId::construct(node, ctx.bounds(), storage).expect("universe");
    let object = ObjectId::construct("widget".to_owned(), ctx.bounds(), storage)
        .expect("object identity");
    let reference = ObjectReference::construct(
        universe,
        clause.context().checked_copy(ctx.bounds(), storage).expect("object type"),
        object,
        ctx.bounds(),
        storage,
    )
    .expect("object reference");
    let closure_universe = UniverseId::construct(
        fsl_foundation::node_wire::node_key_from_view(
            reference.universe().root_type().view(),
            ctx.bounds(),
            storage,
        )
        .expect("closure universe key"),
        ctx.bounds(),
        storage,
    )
    .expect("closure universe");
    let closure_object = ObjectReference::construct(
        closure_universe,
        reference
            .object_type()
            .checked_copy(ctx.bounds(), storage)
            .expect("closure object type"),
        ObjectId::construct(
            reference.object().as_str().to_owned(),
            ctx.bounds(),
            storage,
        )
        .expect("closure object identity"),
        ctx.bounds(),
        storage,
    )
    .expect("closure reference");
    let objects = ObjectClosure::new(
        package.checker_record().scope().types(),
        [(
            closure_object,
            vec![(
                "code",
                FieldValue::Present(Value::Integer(Integer::from(7_i64))),
            )],
        )],
        &[],
        ctx.bounds(),
        storage,
    )
    .expect("object fields admit");
    AdmittedObservations {
        usage: Default::default(),
        clause: fsl_foundation::node_wire::node_key_from_view(
            clause.identity().view(),
            ctx.bounds(),
            storage,
        )
        .expect("clause identity"),
        current: Some(Observation {
            identity: DocumentRef {
                authority: "backend-contract".into(),
                identity: "current".into(),
            },
            environment: ObjectEnvironment::new(objects),
            populations: Default::default(),
            out_of_range: vec![],
        }),
        pre: None,
        post: None,
        self_object: reference,
        self_population: None,
        invocation: None,
        self_kind: SelfKind::Object,
        receiver_pre: None,
        receiver_post: None,
        parameters: vec![],
        value_origins: Default::default(),
        result: None,
        created: vec![],
        deleted: vec![],
    }
}
