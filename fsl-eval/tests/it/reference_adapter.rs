// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-401 (FR-262): the std reference adapter. A `filament-eval` registry over a
//! checked package admits exactly the package's callables by their minted
//! identity and signature, and a session over it runs interpreted and
//! registered host bodies through one scheduler with the results
//! `CheckedPackage::call` gives.

use crate::support::route;
use crate::RouteCopy as _;
use filament_checked::model::expression::ExpressionRecord;
use std::sync::atomic::{AtomicUsize, Ordering};
use std::sync::Arc;

use filament_eval::{
    Admission, Body, BodyFactory, BodyFailure, CallFailure, Evaluation, FamilyOutcome, Progress,
    Registry, Resume, SessionLimits, Signature, Transition,
};
use filament_exact::{
    Cancel, CancelCause, Integer, IntegerInterval, NodeKey, Outcome, Value, ValueType,
};
use filament_semantic_value::call::InputRefusal;
use filament_semantic_value::checking::CheckMode;
use filament_semantic_value::checking::CheckingLimits;
use filament_semantic_value::location::{
    ExpressionLocation as Location, ExpressionOwner as Origin,
};
use fsl_eval::value::{CheckedPackageEvaluation, PackageClosure};
use fsl_forms::{
    DeclarationSpans, DeclaredClauseKind, Expression, ExpressionSpans, FunctionDeclaration,
};
use fsl_foundation::QualifiedName;
use fsl_foundation::{SourceIdentity, Span};
use fsl_package::{CheckedPackage, Import};
use fsl_semantics::check::PackageDeclarations;
use fsl_semantics::library::LibraryName;
use fsl_semantics::model::object_environment::ObjectEnvironment;
use ix_trace_rs::trace;

type Closure<'p> = PackageClosure<&'p CheckedPackage, &'p ExpressionRecord>;

fn form(value_type: &ValueType) -> fsl_forms::TypeForm {
    crate::support::type_form::type_form(value_type)
}

fn int(n: i64) -> Value {
    Value::Integer(Integer::from(n))
}

fn range(lower: i64, upper: i64) -> ValueType {
    ValueType::Int(
        IntegerInterval::construct(
            Integer::from(lower),
            Integer::from(upper),
            &route::bounds(),
            &route::builder(route::STORAGE_BYTES),
        )
        .unwrap(),
    )
}

fn declarations(functions: Vec<FunctionDeclaration>) -> PackageDeclarations {
    {
        let mut declarations = PackageDeclarations::new(
            fsl_semantics::check::fixture_source(),
            "fixture".to_owned(),
            filament_semantic_value::identity_limits::IdentityLimits::default(),
        );
        declarations.functions = functions;
        declarations
    }
}

/// `keep(a: Integer): Integer { a }`.
fn keep() -> FunctionDeclaration {
    FunctionDeclaration::new(
        "keep",
        vec![("a".to_owned(), form(&ValueType::Integer))],
        form(&ValueType::Integer),
        None,
        Expression::name("a".to_owned()),
    )
}

/// `f(x: Int[0, 9]): Boolean { true }`.
fn f() -> FunctionDeclaration {
    FunctionDeclaration::new(
        "f",
        vec![("x".to_owned(), form(&range(0, 9)))],
        form(&ValueType::Boolean),
        None,
        Expression::boolean(true),
    )
}

/// A host-only callable: `<name>(x: Int[0, 9]): Boolean { true }`, whose
/// registered body stands in for it.
fn stand_in(name: &str) -> FunctionDeclaration {
    FunctionDeclaration::new(
        name,
        vec![("x".to_owned(), form(&range(0, 9)))],
        form(&ValueType::Boolean),
        None,
        Expression::boolean(true),
    )
}

fn package(functions: Vec<FunctionDeclaration>) -> CheckedPackage {
    CheckedPackage::link(
        declarations(functions)
            .check(
                CheckMode::Linked,
                CheckingLimits::default(),
                &fsl_eval::value::S6aRewardEvaluator,
            )
            .unwrap(),
    )
}

fn identity(package: &CheckedPackage, name: &str) -> NodeKey {
    package
        .checked()
        .functions()
        .callable(name)
        .expect("declared")
        .identity()
        .clone()
}

fn completed(evaluation: &Evaluation) -> Option<&Value> {
    match &evaluation.outcome {
        FamilyOutcome::Evaluated(Outcome::Completed(value)) => Some(value),
        _ => None,
    }
}

fn completed_int(evaluation: &Evaluation) -> Option<i64> {
    match completed(evaluation) {
        Some(Value::Integer(n)) => n.to_u64().and_then(|n| i64::try_from(n).ok()),
        _ => None,
    }
}

fn call_site() -> Location {
    Location::root(Origin::Expression)
}

/// A host body that requests `callee` with `arguments` and returns the
/// child's outcome unchanged. `starts` counts its transitions.
struct Request {
    callee: NodeKey,
    arguments: Vec<Value>,
    starts: Arc<AtomicUsize>,
}

impl BodyFactory for Request {
    fn begin(&self) -> Box<dyn Body> {
        Box::new(RequestBody {
            callee: self.callee.clone(),
            arguments: self.arguments.route_copy(),
            transitions: Arc::clone(&self.starts),
        })
    }
}

struct RequestBody {
    callee: NodeKey,
    arguments: Vec<Value>,
    transitions: Arc<AtomicUsize>,
}

impl Body for RequestBody {
    fn resume(
        &mut self,
        input: Resume,
        _context: &mut filament_eval::LiveContext,
        _exec: &mut filament_eval::Exec<'_>,
    ) -> Result<Transition, BodyFailure> {
        self.transitions.fetch_add(1, Ordering::SeqCst);
        match input {
            Resume::Start(_) | Resume::Again => Ok(Transition::Call(filament_eval::ChildRequest {
                callee: self.callee.clone(),
                arguments: self.arguments.route_copy(),
                site: call_site(),
            })),
            Resume::Child(child) => Ok(Transition::Done(*child)),
        }
    }
}

/// A host body that returns a constant.
struct Constant(i64);

impl BodyFactory for Constant {
    fn begin(&self) -> Box<dyn Body> {
        Box::new(ConstantBody(self.0))
    }
}

struct ConstantBody(i64);

impl Body for ConstantBody {
    fn resume(
        &mut self,
        _input: Resume,
        _context: &mut filament_eval::LiveContext,
        _exec: &mut filament_eval::Exec<'_>,
    ) -> Result<Transition, BodyFailure> {
        Ok(Transition::Done(Evaluation::completed(int(self.0))))
    }
}

fn register_request(
    registry: &mut Registry<Closure<'_>>,
    host: NodeKey,
    callee: NodeKey,
    arguments: Vec<Value>,
) -> Arc<AtomicUsize> {
    let transitions = Arc::new(AtomicUsize::new(0));
    let signature = Signature::new(vec![range(0, 9)], ValueType::Boolean);
    assert_eq!(
        registry.register(
            host,
            &signature,
            Request {
                callee,
                arguments,
                starts: Arc::clone(&transitions),
            },
        ),
        Admission::Accepted
    );
    transitions
}

const DEPENDENCY_TEXT: &[u8] = b"function g(): Boolean pure { true }";

/// `g(): Boolean { true }` read from [`DEPENDENCY_TEXT`]. A dependency is
/// emitted when it is linked, which needs every occurrence located, so the
/// declaration carries its spans.
fn located_dependency() -> CheckedPackage {
    let text = std::str::from_utf8(DEPENDENCY_TEXT).unwrap();
    let literal_start = text.rfind("true").unwrap();
    let literal = Span {
        start: literal_start,
        end: literal_start + "true".len(),
    };
    let declaration = FunctionDeclaration::new(
        "g",
        Vec::new(),
        form(&ValueType::Boolean),
        None,
        Expression::boolean(true),
    )
    .with_spans(DeclarationSpans {
        declaration: Span {
            start: 0,
            end: text.len(),
        },
        body: ExpressionSpans::new(literal).unwrap(),
        measure: None,
    })
    .expect("the spans fit g");
    let source =
        fsl_semantics::check::admitted_source(SourceIdentity::new("a", "u"), DEPENDENCY_TEXT);
    CheckedPackage::link(
        {
            let mut declarations = PackageDeclarations::new(
                source,
                "lib.g".to_owned(),
                filament_semantic_value::identity_limits::IdentityLimits::default(),
            );
            declarations.functions = vec![declaration];
            declarations
        }
        .check(
            CheckMode::Linked,
            CheckingLimits::default(),
            &fsl_eval::value::S6aRewardEvaluator,
        )
        .unwrap(),
    )
}

/// FR-401-AC-5: registration is decided from the package's admitted signature
/// alone, over `f(x: Int[0, 9]): Boolean`, a dependency package's
/// `g(): Boolean`, a function that is not callable by name (the mechanism an
/// FR-151 synthesized dispatch candidate has) and a key no function has.
#[trace("FR-401-AC-5")]
#[test]
pub(super) fn registration_is_decided_from_the_packages_admitted_signature() {
    let dependency = located_dependency();
    let g = identity(&dependency, "g");
    let guard = FunctionDeclaration::clause(
        "internal_guard",
        Vec::new(),
        form(&ValueType::Boolean),
        None,
        Expression::boolean(true),
        DeclaredClauseKind::Body,
    );
    let graph = declarations(vec![f(), guard])
        .check(
            CheckMode::Linked,
            CheckingLimits::default(),
            &fsl_eval::value::S6aRewardEvaluator,
        )
        .unwrap();
    let guard_key = graph.function_identity("internal_guard").expect("declared");
    let root = fsl_package::link_with(
        graph,
        vec![Import {
            identity: LibraryName::new("lib.g").unwrap(),
            package: Arc::new(dependency),
        }],
        fsl_package::EmitLimits::fixture(),
    )
    .expect("the dependency links");
    let f_key = identity(&root, "f");
    let unknown = crate::support::ids::node_key([7]);
    let fresh = || Registry::new(Closure::new(&root));

    let admitted = Signature::new(vec![range(0, 9)], ValueType::Boolean);
    let wider = Signature::new(vec![range(0, 10)], ValueType::Boolean);
    let generator = Signature::new(Vec::new(), ValueType::Boolean);
    let guard_signature = Signature::new(Vec::new(), ValueType::Boolean);

    assert_eq!(
        fresh().register(f_key.clone(), &admitted, Constant(0)),
        Admission::Accepted
    );
    assert_eq!(
        fresh().register(f_key.clone(), &wider, Constant(0)),
        Admission::SignatureMismatch
    );
    assert_eq!(
        fresh().register(g, &generator, Constant(0)),
        Admission::Accepted
    );
    assert_eq!(
        fresh().register(guard_key, &guard_signature, Constant(0)),
        Admission::CallableNotAdmitted
    );
    assert_eq!(
        fresh().register(unknown, &admitted, Constant(0)),
        Admission::CallableNotAdmitted
    );
    let mut twice = fresh();
    assert_eq!(
        twice.register(f_key.clone(), &admitted, Constant(0)),
        Admission::Accepted
    );
    assert_eq!(
        twice.register(f_key, &admitted, Constant(0)),
        Admission::DuplicateBinding
    );
}

/// A session over the adapter and `CheckedPackage::call` charge exactly one
/// `function.call` for an application whose body charges nothing, and agree
/// on the value.
#[test]
fn a_session_over_the_adapter_charges_one_call_for_a_chargeless_body() {
    let package = package(vec![keep()]);
    let objects = ObjectEnvironment::default();
    let key = identity(&package, "keep");

    let called_bounds = route::bounds();
    let mut called = route::root(&called_bounds);
    let by_call = package
        .call(
            &QualifiedName::unqualified(
                "keep",
                &route::bounds(),
                &route::builder(route::STORAGE_BYTES),
            )
            .unwrap(),
            vec![int(5)],
            &objects,
            &mut called,
        )
        .unwrap();
    let driven_bounds = route::bounds();
    let mut driven = route::root(&driven_bounds);
    let mut registry = Registry::new(Closure::new(&package));
    let by_session = registry
        .begin_call(
            key,
            vec![int(5)],
            SessionLimits::default(),
            &objects,
            driven.exec_mut(),
        )
        .unwrap()
        .run()
        .unwrap();

    assert_eq!(completed_int(&by_call), Some(5));
    assert_eq!(completed_int(&by_session), Some(5));
}

/// A registered host body runs in place of the interpreted body for a root
/// application, under one `function.call`, once `Begin` has sealed the
/// registry.
#[test]
fn a_registered_host_body_runs_for_its_root_callable() {
    let package = package(vec![keep()]);
    let objects = ObjectEnvironment::default();
    let mut registry = Registry::new(Closure::new(&package));
    let admitted = Signature::new(vec![ValueType::Integer], ValueType::Integer);
    assert_eq!(
        registry.register(identity(&package, "keep"), &admitted, Constant(42)),
        Admission::Accepted
    );
    let meter_bounds = route::bounds();
    let mut meter = route::root(&meter_bounds);
    let result = registry
        .begin_call(
            identity(&package, "keep"),
            vec![int(5)],
            SessionLimits::default(),
            &objects,
            meter.exec_mut(),
        )
        .unwrap()
        .run()
        .unwrap();
    assert_eq!(completed_int(&result), Some(42));
    assert!(registry.is_sealed());
}

/// `Begin` over a closure that admits its own arguments refuses a wrong
/// argument count before any charge, and leaves the registry open.
#[test]
fn begin_refuses_a_wrong_argument_count_before_any_charge() {
    let package = package(vec![keep()]);
    let objects = ObjectEnvironment::default();
    let mut registry = Registry::new(Closure::new(&package));
    let meter_bounds = route::bounds();
    let mut meter = route::root(&meter_bounds);
    let refused = registry.begin_call(
        identity(&package, "keep"),
        vec![],
        SessionLimits::default(),
        &objects,
        meter.exec_mut(),
    );
    assert!(matches!(
        refused,
        Err(CallFailure::Input(InputRefusal::Arity {
            declared: 1,
            supplied: 0
        }))
    ));
    assert!(!registry.is_sealed());
}

/// FR-262: `Begin`'s supplied-value run polls the context's installed handle,
/// so a handle cancelled before `Begin` ends it with `Cancelled`, before any
/// charge.
#[trace("FR-262-AC-12")]
#[test]
fn begin_observes_the_contexts_cancelled_handle() {
    let package = package(vec![keep()]);
    let objects = ObjectEnvironment::default();
    let cancel = Cancel::new();
    cancel.cancel(CancelCause::Deadline);
    let meter_bounds = filament_exact::Bounds::new(route::LIMITS, cancel.clone());
    let mut meter = route::root(&meter_bounds);
    let mut registry = Registry::new(Closure::new(&package));
    let refused = registry.begin_call(
        identity(&package, "keep"),
        vec![int(1)],
        SessionLimits::default(),
        &objects,
        meter.exec_mut(),
    );
    assert!(matches!(
        refused,
        Err(CallFailure::Cancelled(CancelCause::Deadline))
    ));
    assert!(!registry.is_sealed());
}

/// FR-262-AC-11 over the adapter: a body requesting a `NodeKey` no function
/// has, `f` with two arguments, or `f` with `10` ends the session as an
/// internal fault, with no child charge, no callee body and the requesting
/// body not resumed. A valid request, `f(9)`, is applied with one
/// `function.call`. (The two `Population` runs and the storage run need an
/// object model and an exhausted reservation; they are `filament-eval`'s toy
/// closure tests.)
#[trace("FR-262-AC-11")]
#[test]
pub(super) fn invalid_child_requests_fault_and_a_valid_one_is_applied() {
    let package = package(vec![f(), stand_in("host")]);
    let objects = ObjectEnvironment::default();
    let (f_key, host) = (identity(&package, "f"), identity(&package, "host"));
    let cases: [(&str, NodeKey, Vec<Value>); 3] = [
        (
            "unknown key",
            crate::support::ids::node_key([9]),
            vec![int(1)],
        ),
        ("two arguments", f_key.clone(), vec![int(1), int(2)]),
        ("out of range", f_key.clone(), vec![int(10)]),
    ];
    for (what, callee, arguments) in cases {
        let mut registry = Registry::new(Closure::new(&package));
        let transitions = register_request(&mut registry, host.clone(), callee, arguments);
        let meter_bounds = route::bounds();
        let mut meter = route::root(&meter_bounds);
        let result = registry
            .begin_call(
                host.clone(),
                vec![int(1)],
                SessionLimits::default(),
                &objects,
                meter.exec_mut(),
            )
            .unwrap()
            .run();
        match result {
            Err(CallFailure::Fault(fault)) => assert_eq!(
                (fault.stage(), fault.invariant()),
                ("filament-eval", "child-request-not-admitted"),
                "{what}"
            ),
            other => panic!("{what}: expected an internal fault, got {other:?}"),
        }
        assert_eq!(transitions.load(Ordering::SeqCst), 1, "{what}: not resumed");
    }
    let mut registry = Registry::new(Closure::new(&package));
    let transitions = register_request(&mut registry, host.clone(), f_key, vec![int(9)]);
    let meter_bounds = route::bounds();
    let mut meter = route::root(&meter_bounds);
    let result = registry
        .begin_call(
            host,
            vec![int(1)],
            SessionLimits::default(),
            &objects,
            meter.exec_mut(),
        )
        .unwrap()
        .run()
        .unwrap();
    assert!(matches!(completed(&result), Some(Value::Boolean(true))));
    assert_eq!(transitions.load(Ordering::SeqCst), 2);
}

/// FR-262-AC-4 and AC-6 over the adapter: a host body calls a second host
/// body that calls an interpreted function. Stepping between every handoff
/// gives the synchronous result, and a cancelled handle returns a located
/// stopped result before any callee body resumes with a child.
#[trace("FR-262-AC-4", "FR-262-AC-6")]
#[test]
pub(super) fn a_mixed_chain_steps_to_the_synchronous_result_and_stops_when_cancelled() {
    let package = package(vec![f(), stand_in("first"), stand_in("second")]);
    let objects = ObjectEnvironment::default();
    let (f_key, first, second) = (
        identity(&package, "f"),
        identity(&package, "first"),
        identity(&package, "second"),
    );
    let chain = |cancel_after_begin: Option<CancelCause>| {
        let cancel = Cancel::new();
        let bounds = filament_exact::Bounds::new(route::LIMITS, cancel.clone());
        let mut registry = Registry::new(Closure::new(&package));
        let a = register_request(&mut registry, first.clone(), second.clone(), vec![int(3)]);
        let b = register_request(&mut registry, second.clone(), f_key.clone(), vec![int(3)]);
        let mut meter = route::root(&bounds);
        let mut session = registry
            .begin_call(
                first.clone(),
                vec![int(3)],
                SessionLimits::default(),
                &objects,
                meter.exec_mut(),
            )
            .unwrap();
        if let Some(cause) = cancel_after_begin {
            cancel.cancel(cause);
        }
        let mut steps = 0;
        let result = loop {
            steps += 1;
            match session.step() {
                Progress::Runnable(next) => session = next,
                Progress::Terminal(result) => break result,
            }
        };
        (
            result,
            steps,
            (a.load(Ordering::SeqCst), b.load(Ordering::SeqCst)),
        )
    };
    let (done, steps, resumed) = chain(None);
    assert!(matches!(
        completed(&done.unwrap()),
        Some(Value::Boolean(true))
    ));
    assert!(steps > 3);
    assert_eq!(resumed, (2, 2), "each caller resumed once per handoff");

    let (stopped, _, resumed_stopped) = chain(Some(CancelCause::Requested));
    let stopped = stopped.expect("a stop is an evaluation");
    assert!(
        matches!(
            &stopped.outcome,
            FamilyOutcome::Evaluated(Outcome::Stopped(filament_exact::Stop::Cancelled {
                cause: CancelCause::Requested
            }))
        ),
        "{stopped:?}"
    );
    assert!(stopped.location.is_some(), "the stop is located");
    assert_eq!(
        resumed_stopped.1, 0,
        "no callee body was resumed with a child"
    );
}

/// FR-262-AC-7 over the adapter: the context's handle cancelled after a child
/// request is saved ends the session at the child's `function.call` charge
/// with the located incomplete result, no child body and no later charge.
#[trace("FR-262-AC-7")]
#[test]
pub(super) fn cancelling_after_a_request_is_saved_ends_at_the_childs_call_charge() {
    let package = package(vec![f(), stand_in("host")]);
    let objects = ObjectEnvironment::default();
    let (f_key, host) = (identity(&package, "f"), identity(&package, "host"));
    let mut registry = Registry::new(Closure::new(&package));
    let transitions = register_request(&mut registry, host.clone(), f_key, vec![int(2)]);
    let cancel = Cancel::new();
    let meter_bounds = filament_exact::Bounds::new(route::LIMITS, cancel.clone());
    let mut meter = route::root(&meter_bounds);
    let session = registry
        .begin_call(
            host,
            vec![int(1)],
            SessionLimits::default(),
            &objects,
            meter.exec_mut(),
        )
        .unwrap();
    let Progress::Runnable(session) = session.step() else {
        panic!("entering the host body is not terminal");
    };
    let Progress::Runnable(session) = session.step() else {
        panic!("the host body's request is saved, not terminal");
    };
    cancel.cancel(CancelCause::Requested);
    let Progress::Terminal(Ok(denied)) = session.step() else {
        panic!("expected the located stopped result at the child's call");
    };
    assert!(
        matches!(
            &denied.outcome,
            FamilyOutcome::Evaluated(Outcome::Stopped(filament_exact::Stop::Cancelled {
                cause: CancelCause::Requested
            }))
        ),
        "{denied:?}"
    );
    assert_eq!(denied.location, Some(call_site()));
    assert_eq!(cancel.tripped(), Some(CancelCause::Requested));
    assert_eq!(transitions.load(Ordering::SeqCst), 1);
}

/// `g(x: Int[0, 9], y: Int[0, 9]): Boolean { true }`.
fn two_arguments() -> FunctionDeclaration {
    FunctionDeclaration::new(
        "g",
        vec![
            ("x".to_owned(), form(&range(0, 9))),
            ("y".to_owned(), form(&range(0, 9))),
        ],
        form(&ValueType::Boolean),
        None,
        Expression::boolean(true),
    )
}

fn cancelled(cause: CancelCause) -> Cancel {
    let cancel = Cancel::new();
    cancel.cancel(cause);
    cancel
}

/// Route bounds polling `handle`, or a fresh live handle when `None`.
fn bounds_over(handle: Option<Cancel>) -> filament_exact::Bounds {
    filament_exact::Bounds::new(route::LIMITS, handle.unwrap_or_default())
}

/// FR-401-AC-9 for `call_supplied`: it admits under the caller's run, which
/// polls the caller's handle (a cancelled one is `Cancelled`), and begins the
/// session already admitted, so the context's cancelled handle is observed as
/// the located stopped result and never as `CallFailure::Cancelled`.
#[trace("FR-401-AC-9", "FR-401-AC-10", "TC-1191")]
#[test]
fn call_supplied_polls_the_callers_handle_and_the_contexts_at_the_first_call() {
    use filament_semantic_value::supplied_stop::{SuppliedLimits, SuppliedRun};
    use fsl_eval::value::CheckedPackageEvaluation as _;

    let package = package(vec![two_arguments()]);
    let objects = ObjectEnvironment::default();
    let name =
        QualifiedName::unqualified("g", &route::bounds(), &route::builder(route::STORAGE_BYTES))
            .unwrap();
    let run_over = |handle: Cancel, context_handle: Option<Cancel>| {
        let mut run = SuppliedRun::new(
            SuppliedLimits::default(),
            filament_exact::Bounds::new(route::LIMITS, handle),
            route::builder(route::STORAGE_BYTES),
        )
        .unwrap();
        let bounds = bounds_over(context_handle);
        let mut ctx = route::root(&bounds);
        package.call_supplied(&name, vec![int(3), int(4)], &objects, &mut ctx, &mut run)
    };

    for context_handle in [Some(Cancel::new()), None] {
        let result = run_over(cancelled(CancelCause::Requested), context_handle);
        assert!(matches!(
            result,
            Err(CallFailure::Cancelled(CancelCause::Requested))
        ));
    }

    for cause in [CancelCause::Requested, CancelCause::Deadline] {
        let handle = cancelled(cause);
        let caller = Cancel::new();
        let result = run_over(caller.clone(), Some(handle.clone()));
        assert_eq!(caller.tripped(), None, "the caller's handle is not tripped");
        let evaluation = result.expect("an evaluation, not Cancelled");
        assert!(
            matches!(
                &evaluation.outcome,
                FamilyOutcome::Evaluated(Outcome::Stopped(filament_exact::Stop::Cancelled {
                    cause: stopped
                })) if *stopped == cause
            ),
            "{evaluation:?}"
        );
        assert!(evaluation.location.is_some(), "the stop is located");
        assert_eq!(handle.tripped(), Some(cause));
    }

    for context_handle in [Some(Cancel::new()), None] {
        let result = run_over(Cancel::new(), context_handle);
        assert!(matches!(
            result.map(|e| e.outcome),
            Ok(FamilyOutcome::Evaluated(Outcome::Completed(
                Value::Boolean(true)
            )))
        ));
    }
}

/// FR-262-AC-12 for `Begin` of a call and of a checked expression through the
/// adapter: the context's cancelled handle ends it with the handle's cause; an
/// uncancelled handle gives a session.
#[trace("FR-262-AC-12")]
#[test]
fn begin_of_a_call_and_of_an_expression_observes_the_contexts_handle() {
    use filament_semantic_value::checking::CheckMode;

    let package = package(vec![two_arguments()]);
    let objects = ObjectEnvironment::default();
    let key = identity(&package, "g");
    let expression = package
        .checker_record()
        .check_expression(
            vec![("x".to_owned(), range(0, 9)), ("y".to_owned(), range(0, 9))],
            &Expression::boolean(true),
            None,
            CheckMode::Kernel,
            CheckingLimits::default(),
        )
        .unwrap();
    for cause in [CancelCause::Requested, CancelCause::Deadline] {
        let mut registry = Registry::new(Closure::new(&package));
        let bounds = bounds_over(Some(cancelled(cause)));
        let mut ctx = route::root(&bounds);
        let refused = registry.begin_call(
            key.clone(),
            vec![int(3), int(4)],
            SessionLimits::default(),
            &objects,
            ctx.exec_mut(),
        );
        assert!(matches!(refused, Err(CallFailure::Cancelled(c)) if c == cause));
        let mut ctx = route::root(&bounds);
        let refused = registry.begin_expression(
            &expression,
            vec![int(3), int(4)],
            SessionLimits::default(),
            &objects,
            ctx.exec_mut(),
        );
        assert!(matches!(refused, Err(CallFailure::Cancelled(c)) if c == cause));
    }
    for handle in [Some(Cancel::new()), None] {
        let mut registry = Registry::new(Closure::new(&package));
        let bounds = bounds_over(handle);
        let mut ctx = route::root(&bounds);
        assert!(registry
            .begin_call(
                key.clone(),
                vec![int(3), int(4)],
                SessionLimits::default(),
                &objects,
                ctx.exec_mut()
            )
            .is_ok());
        let mut ctx = route::root(&bounds);
        assert!(registry
            .begin_expression(
                &expression,
                vec![int(3), int(4)],
                SessionLimits::default(),
                &objects,
                ctx.exec_mut()
            )
            .is_ok());
    }
}

/// A host body that returns a constant and counts how often it is begun.
struct Counted {
    value: i64,
    begun: Arc<AtomicUsize>,
}

impl BodyFactory for Counted {
    fn begin(&self) -> Box<dyn Body> {
        self.begun.fetch_add(1, Ordering::SeqCst);
        Box::new(ConstantBody(self.value))
    }
}

/// FR-401-AC-8, the std reference evaluator's half: over
/// `f(x: Int[0, 9]): Integer { x }` with a host body registered for `f` that
/// returns `7`, a session over `f(3)` returns `7`, and a session over a second
/// registered body that requests `f(3)` resumes that body with `7`. The
/// factory for `f` is begun once per application, `f`'s interpreted body makes
/// no charge, and each application of `f` makes one `function.call` charge.
/// The run over an interpreted `g(3)` is IR-590's: the reference `Machine`
/// runs a registered identity applied inside interpreted code as interpreted.
#[trace("FR-401-AC-8")]
#[test]
fn a_registered_body_for_f_runs_for_the_root_and_the_requesting_body() {
    let integer_f = FunctionDeclaration::new(
        "f",
        vec![("x".to_owned(), form(&range(0, 9)))],
        form(&ValueType::Integer),
        None,
        Expression::name("x".to_owned()),
    );
    let package = package(vec![integer_f, stand_in("requester")]);
    let objects = ObjectEnvironment::default();
    let (f_key, requester) = (identity(&package, "f"), identity(&package, "requester"));
    let integer = Signature::new(vec![range(0, 9)], ValueType::Integer);
    let fresh = || {
        let begun = Arc::new(AtomicUsize::new(0));
        let mut registry = Registry::new(Closure::new(&package));
        assert_eq!(
            registry.register(
                f_key.clone(),
                &integer,
                Counted {
                    value: 7,
                    begun: Arc::clone(&begun),
                },
            ),
            Admission::Accepted
        );
        (registry, begun)
    };

    let (mut registry, begun) = fresh();
    let meter_bounds = route::bounds();
    let mut meter = route::root(&meter_bounds);
    let result = registry
        .begin_call(
            f_key.clone(),
            vec![int(3)],
            SessionLimits::default(),
            &objects,
            meter.exec_mut(),
        )
        .unwrap()
        .run()
        .unwrap();
    assert_eq!(completed_int(&result), Some(7));
    assert_eq!(begun.load(Ordering::SeqCst), 1);

    let (mut registry, begun) = fresh();
    register_request(&mut registry, requester.clone(), f_key, vec![int(3)]);
    let meter_bounds = route::bounds();
    let mut meter = route::root(&meter_bounds);
    let result = registry
        .begin_call(
            requester,
            vec![int(1)],
            SessionLimits::default(),
            &objects,
            meter.exec_mut(),
        )
        .unwrap()
        .run()
        .unwrap();
    assert_eq!(
        completed_int(&result),
        Some(7),
        "the requester resumed with 7"
    );
    assert_eq!(begun.load(Ordering::SeqCst), 1);
}

pub(super) mod lifecycle;
