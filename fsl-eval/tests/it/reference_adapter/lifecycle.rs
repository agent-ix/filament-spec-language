// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-262-AC-3, AC-5, AC-8, AC-10 and AC-13 over the std reference adapter:
//! registry sealing and first-wins binding, stepped and run applications, a
//! polling body that saves a local across a child request, a prepared entry
//! against the synchronous reference, cancellation after Begin, and the
//! checked body root location of an own and an imported callable.
//!
//! This module is a child of `reference_adapter` so it reuses that file's
//! harness.

use super::*;
use crate::support::route;
use filament_eval::{CheckedClosure, ExecutionBackendChoice, LiveContext, RequestRefusal};
use filament_exact::IeeeFlag;
use filament_semantic_value::loss::{LocatedLoss, ValueLoss};
use fsl_eval::execution::{
    CallLimits, ExecuteLimits, ExecuteRequest, ExecuteSelection, ExecutionBackend, Interpreter,
    PrepareLimits, PreparedCall, PreparedEntries, SuppliedBackends,
};
use fsl_forms::BinaryOperator;

struct MissingRoot<C>(C);

impl<C: CheckedClosure> CheckedClosure for MissingRoot<C> {
    type Expression = C::Expression;
    type Environment = C::Environment;
    type Task = C::Task;

    fn admits_signature(&self, callable: &NodeKey, expected: &Signature) -> Option<bool> {
        self.0.admits_signature(callable, expected)
    }

    fn root_call_site(&self, _callable: &NodeKey) -> Option<Location> {
        None
    }

    fn admit_call(
        &self,
        callable: &NodeKey,
        arguments: &[Value],
        environment: &Self::Environment,
        exec: &filament_eval::Exec<'_>,
    ) -> Result<(), CallFailure> {
        self.0.admit_call(callable, arguments, environment, exec)
    }

    fn admit_request(
        &self,
        callable: &NodeKey,
        arguments: &[Value],
        environment: &Self::Environment,
        exec: &filament_eval::Exec<'_>,
    ) -> Result<(), RequestRefusal> {
        self.0.admit_request(callable, arguments, environment, exec)
    }

    fn admit_expression(
        &self,
        expression: &Self::Expression,
        parameters: &[Value],
        environment: &Self::Environment,
        exec: &filament_eval::Exec<'_>,
    ) -> Result<(), CallFailure> {
        self.0
            .admit_expression(expression, parameters, environment, exec)
    }

    fn bind_call(
        &self,
        callable: &NodeKey,
        arguments: Vec<Value>,
        environment: &Self::Environment,
    ) -> Result<Self::Task, filament_semantic_value::catalog::InternalFault> {
        self.0.bind_call(callable, arguments, environment)
    }

    fn bind_expression(
        &self,
        expression: &Self::Expression,
        parameters: Vec<Value>,
        environment: &Self::Environment,
        exec: &filament_eval::Exec<'_>,
    ) -> Result<Self::Task, filament_eval::BindFailure> {
        self.0
            .bind_expression(expression, parameters, environment, exec)
    }

    fn advance(
        &self,
        task: &mut Self::Task,
        delivered: Option<Evaluation>,
        context: &mut LiveContext,
        environment: &Self::Environment,
        exec: &mut filament_eval::Exec<'_>,
    ) -> Result<Transition, filament_eval::BodyFailure> {
        self.0.advance(task, delivered, context, environment, exec)
    }
}

fn int_signature() -> Signature {
    Signature::new(vec![ValueType::Integer], ValueType::Integer)
}

/// `<name>(a: Integer): Integer { a }`.
fn identity_function(name: &str) -> FunctionDeclaration {
    FunctionDeclaration::new(
        name,
        vec![("a".to_owned(), form(&ValueType::Integer))],
        form(&ValueType::Integer),
        None,
        Expression::name("a".to_owned()),
    )
}

/// A host body that returns `value` and counts how often its factory begins.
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

fn counted(value: i64, begun: &Arc<AtomicUsize>) -> Counted {
    Counted {
        value,
        begun: Arc::clone(begun),
    }
}

fn begun(counter: &Arc<AtomicUsize>) -> usize {
    counter.load(Ordering::SeqCst)
}

/// FR-262-AC-3: in an open registry the first factory for an admitted identity
/// is accepted and a second factory, or the first again, is a duplicate that
/// leaves the binding alone. A failed Begin leaves registration open, a
/// successful one seals it, after which the seal is reported before a
/// duplicate and for an unbound identity alike. The session and a later
/// session keep the first binding, and ending a session does not reopen it.
/// Registration invokes no factory.
#[trace("FR-262-AC-3")]
#[test]
pub(crate) fn registration_is_first_wins_and_a_successful_begin_seals_it() {
    let package = package(vec![
        identity_function("host"),
        identity_function("extra"),
        identity_function("late"),
    ]);
    let objects = ObjectEnvironment::default();
    let (host, extra, late) = (
        identity(&package, "host"),
        identity(&package, "extra"),
        identity(&package, "late"),
    );
    let (a, b, c) = (
        Arc::new(AtomicUsize::new(0)),
        Arc::new(AtomicUsize::new(0)),
        Arc::new(AtomicUsize::new(0)),
    );
    let mut registry = Registry::new(Closure::new(&package));
    let signature = int_signature();

    assert_eq!(
        registry.register(host.clone(), &signature, counted(1, &a)),
        Admission::Accepted
    );
    assert_eq!(
        registry.register(host.clone(), &signature, counted(2, &b)),
        Admission::DuplicateBinding
    );
    assert_eq!(
        registry.register(host.clone(), &signature, counted(1, &a)),
        Admission::DuplicateBinding
    );
    assert_eq!(
        (begun(&a), begun(&b)),
        (0, 0),
        "registration invokes no factory"
    );

    // A failed Begin (an arity refusal) leaves registration open.
    let refused_meter_bounds = route::bounds();
    let mut refused_meter = route::root(&refused_meter_bounds);
    let refused = registry.begin_call(
        host.clone(),
        Vec::new(),
        SessionLimits::default(),
        &objects,
        refused_meter.exec_mut(),
    );
    assert!(matches!(refused, Err(CallFailure::Input(_))));
    assert!(!registry.is_sealed());
    assert_eq!(
        registry.register(extra.clone(), &signature, counted(3, &c)),
        Admission::Accepted,
        "the failed Begin left registration open"
    );

    // A successful Begin seals before any factory runs or charge is made.
    let meter_bounds = route::bounds();
    let mut meter = route::root(&meter_bounds);
    let session = registry
        .begin_call(
            host.clone(),
            vec![int(7)],
            SessionLimits::default(),
            &objects,
            meter.exec_mut(),
        )
        .expect("admitted call");
    assert!(registry.is_sealed());
    assert_eq!(begun(&a), 0, "sealing invokes no factory");
    assert_eq!(
        registry.register(host.clone(), &signature, counted(2, &b)),
        Admission::RegistrySealed,
        "the seal is reported before the duplicate"
    );
    assert_eq!(
        registry.register(late, &signature, counted(2, &b)),
        Admission::RegistrySealed,
        "a different admitted identity is sealed out too"
    );
    let first = session.run().expect("application");
    assert_eq!(completed_int(&first), Some(1), "the first binding runs");
    assert!(registry.is_sealed(), "a session's end does not reopen it");
    assert_eq!(
        registry.register(host.clone(), &signature, counted(2, &b)),
        Admission::RegistrySealed
    );

    let again_bounds = route::bounds();
    let mut again = route::root(&again_bounds);
    let later = registry
        .begin_call(
            host,
            vec![int(7)],
            SessionLimits::default(),
            &objects,
            again.exec_mut(),
        )
        .expect("admitted call")
        .run()
        .expect("application");
    assert_eq!(completed_int(&later), Some(1), "a later session keeps A");
    assert_eq!((begun(&a), begun(&b)), (2, 0));
}

/// `one(x: Int[0, 9]): Int[0, 9] { x }` and
/// `add(a: Int[0, 9], b: Int[0, 9]): Integer { a + b }`.
fn one_and_add() -> Vec<FunctionDeclaration> {
    vec![
        FunctionDeclaration::new(
            "one",
            vec![("x".to_owned(), form(&range(0, 9)))],
            form(&range(0, 9)),
            None,
            Expression::name("x".to_owned()),
        ),
        FunctionDeclaration::new(
            "add",
            vec![
                ("a".to_owned(), form(&range(0, 9))),
                ("b".to_owned(), form(&range(0, 9))),
            ],
            form(&ValueType::Integer),
            None,
            Expression::binary(
                BinaryOperator::Add,
                Expression::name("a".to_owned()),
                Expression::name("b".to_owned()),
            ),
        ),
    ]
}

/// The package over `functions` and the checked expression `source`.
fn with_expression(
    functions: Vec<FunctionDeclaration>,
    source: &Expression,
) -> (
    CheckedPackage,
    filament_checked::model::expression::ExpressionRecord,
) {
    let graph = declarations(functions)
        .check(
            CheckMode::Linked,
            CheckingLimits::default(),
            &fsl_eval::value::S6aRewardEvaluator,
        )
        .unwrap();
    let expression = graph
        .check_expression(
            Vec::new(),
            source,
            Some(&ValueType::Integer),
            CheckMode::Linked,
            CheckingLimits::default(),
        )
        .unwrap();
    (CheckedPackage::link(graph), expression)
}

fn run_expression(
    package: &CheckedPackage,
    expression: &filament_checked::model::expression::ExpressionRecord,
    bounds: &filament_exact::Bounds,
    stepped: bool,
    cancel_after_begin: Option<(&Cancel, CancelCause)>,
) -> Result<Evaluation, CallFailure> {
    let objects = ObjectEnvironment::default();
    let mut registry = Registry::new(Closure::new(package));
    let mut ctx = route::root(bounds);
    let mut session = registry
        .begin_expression(
            expression,
            Vec::new(),
            SessionLimits::default(),
            &objects,
            ctx.exec_mut(),
        )
        .expect("admitted expression");
    if let Some((cancel, cause)) = cancel_after_begin {
        cancel.cancel(cause);
    }
    if stepped {
        loop {
            match session.step() {
                Progress::Runnable(next) => session = next,
                Progress::Terminal(result) => break result,
            }
        }
    } else {
        session.run()
    }
}

/// FR-262-AC-5: `add(one(1), one(2))` completes alike whether it is run or
/// stepped, a handle cancelled after Begin and before the run stops it with a
/// located result, and a rejected root input invokes no body.
#[trace("FR-262-AC-5")]
#[test]
pub(crate) fn argument_applications_complete_alike_stepped_and_stop_located_when_cancelled() {
    let source = Expression::call(
        "add".to_owned(),
        vec![
            Expression::call("one".to_owned(), vec![Expression::integer(1_i64)]),
            Expression::call("one".to_owned(), vec![Expression::integer(2_i64)]),
        ],
    );
    let (package, expression) = with_expression(one_and_add(), &source);

    let bounds = route::bounds();
    let done = run_expression(&package, &expression, &bounds, false, None).unwrap();
    assert_eq!(completed_int(&done), Some(3));
    let stepped = run_expression(&package, &expression, &bounds, true, None).unwrap();
    assert_eq!(
        format!("{stepped:?}"),
        format!("{done:?}"),
        "steps change nothing"
    );
    // The `Debug` above names only the kind of a completed value.
    assert_eq!(completed_int(&stepped), completed_int(&done));

    let cancel = Cancel::new();
    let cancelled = filament_exact::Bounds::new(route::LIMITS, cancel.clone());
    let stopped = run_expression(
        &package,
        &expression,
        &cancelled,
        false,
        Some((&cancel, CancelCause::Deadline)),
    )
    .expect("a cancelled run is an evaluation");
    assert!(
        matches!(
            stopped.outcome,
            FamilyOutcome::Evaluated(Outcome::Stopped(filament_exact::Stop::Cancelled {
                cause: CancelCause::Deadline
            }))
        ),
        "{stopped:?}"
    );
    assert!(stopped.location.is_some(), "the stop is located");

    // A rejected root input invokes no body.
    let host_package = package_of_host();
    let host = identity(&host_package, "host");
    let invoked = Arc::new(AtomicUsize::new(0));
    let mut registry = Registry::new(Closure::new(&host_package));
    assert_eq!(
        registry.register(host.clone(), &int_signature(), counted(9, &invoked)),
        Admission::Accepted
    );
    let objects = ObjectEnvironment::default();
    for arguments in [vec![], vec![int(1), int(2)], vec![Value::Boolean(true)]] {
        let mut ctx = route::root(&bounds);
        let refused = registry.begin_call(
            host.clone(),
            arguments,
            SessionLimits::default(),
            &objects,
            ctx.exec_mut(),
        );
        assert!(matches!(refused, Err(CallFailure::Input(_))));
    }
    assert_eq!(begun(&invoked), 0, "no body was invoked");
}

fn package_of_host() -> CheckedPackage {
    package(vec![identity_function("host")])
}

/// A body that polls its handle, saves its argument as a local, requests a
/// child, polls again and returns the child's value plus the local, keeping
/// the child's losses.
struct ChargingRelay {
    target: NodeKey,
    resumed: Arc<AtomicUsize>,
    begun: Arc<AtomicUsize>,
}

impl BodyFactory for ChargingRelay {
    fn begin(&self) -> Box<dyn Body> {
        self.begun.fetch_add(1, Ordering::SeqCst);
        Box::new(ChargingBody {
            target: self.target.clone(),
            resumed: Arc::clone(&self.resumed),
            saved: 0,
        })
    }
}

struct ChargingBody {
    target: NodeKey,
    resumed: Arc<AtomicUsize>,
    saved: i64,
}

impl ChargingBody {
    /// The body's own poll of its handle; a stop ends the body with the
    /// located stopped evaluation, as the `Body` contract says.
    fn work(exec: &filament_eval::Exec<'_>) -> Option<Transition> {
        let stop = exec.bounds().poll().err()?;
        let mut done = Evaluation::completed(int(0));
        done.outcome = FamilyOutcome::Evaluated(Outcome::Stopped(stop));
        done.location = Some(call_site());
        Some(Transition::Done(done))
    }
}

impl Body for ChargingBody {
    fn resume(
        &mut self,
        input: Resume,
        _context: &mut filament_eval::LiveContext,
        exec: &mut filament_eval::Exec<'_>,
    ) -> Result<Transition, BodyFailure> {
        self.resumed.fetch_add(1, Ordering::SeqCst);
        if let Some(done) = Self::work(exec) {
            return Ok(done);
        }
        match input {
            Resume::Start(arguments) => {
                self.saved = match arguments.first() {
                    Some(Value::Integer(n)) => i64::try_from(n.to_u64().unwrap()).unwrap(),
                    other => panic!("an Integer argument, not {other:?}"),
                };
                Ok(Transition::Call(filament_eval::ChildRequest {
                    callee: self.target.clone(),
                    arguments,
                    site: call_site(),
                }))
            }
            Resume::Child(child) => {
                let value = match &child.outcome {
                    FamilyOutcome::Evaluated(Outcome::Completed(Value::Integer(n))) => {
                        i64::try_from(n.to_u64().unwrap()).unwrap()
                    }
                    other => panic!("a completed child, not {other:?}"),
                };
                let mut done = Evaluation::completed(int(value + self.saved));
                done.losses = child.losses;
                Ok(Transition::Done(done))
            }
            Resume::Again => panic!("the charging body never yields"),
        }
    }
}

/// The Inexact loss a lossy child reports.
fn inexact_loss() -> LocatedLoss {
    LocatedLoss {
        location: call_site(),
        loss: ValueLoss::IeeeFlags([IeeeFlag::Inexact].into_iter().collect()),
    }
}

/// A child host body that returns `1` with one loss record.
struct Lossy;

impl BodyFactory for Lossy {
    fn begin(&self) -> Box<dyn Body> {
        Box::new(LossyBody)
    }
}

struct LossyBody;

impl Body for LossyBody {
    fn resume(
        &mut self,
        _input: Resume,
        _context: &mut filament_eval::LiveContext,
        _exec: &mut filament_eval::Exec<'_>,
    ) -> Result<Transition, BodyFailure> {
        let mut done = Evaluation::completed(int(1));
        done.losses = vec![inexact_loss()];
        Ok(Transition::Done(done))
    }
}

struct Relay {
    resumed: Arc<AtomicUsize>,
    begun: Arc<AtomicUsize>,
}

fn register_relay(registry: &mut Registry<Closure<'_>>, host: NodeKey, target: NodeKey) -> Relay {
    let relay = Relay {
        resumed: Arc::new(AtomicUsize::new(0)),
        begun: Arc::new(AtomicUsize::new(0)),
    };
    assert_eq!(
        registry.register(
            host,
            &int_signature(),
            ChargingRelay {
                target,
                resumed: Arc::clone(&relay.resumed),
                begun: Arc::clone(&relay.begun),
            },
        ),
        Admission::Accepted
    );
    relay
}

fn drive(session: filament_eval::Session<'_, '_, Closure<'_>>) -> Result<Evaluation, CallFailure> {
    let mut session = session;
    loop {
        match session.step() {
            Progress::Runnable(next) => session = next,
            Progress::Terminal(result) => break result,
        }
    }
}

/// FR-262-AC-8: a body polls its handle, saves a local, requests a child and
/// continues with the child's value. Each body transition and the child occur
/// exactly once across steps, and the child's loss record survives the
/// hand-off.
#[trace("FR-262-AC-8")]
#[test]
pub(crate) fn a_charging_body_runs_each_transition_once_and_keeps_the_childs_losses() {
    let package = package(vec![identity_function("host"), identity_function("lossy")]);
    let objects = ObjectEnvironment::default();
    let (host, lossy) = (identity(&package, "host"), identity(&package, "lossy"));
    let mut registry = Registry::new(Closure::new(&package));
    let relay = register_relay(&mut registry, host.clone(), lossy.clone());
    let child_begun = Arc::new(AtomicUsize::new(0));
    struct CountedLossy(Arc<AtomicUsize>);
    impl BodyFactory for CountedLossy {
        fn begin(&self) -> Box<dyn Body> {
            self.0.fetch_add(1, Ordering::SeqCst);
            Lossy.begin()
        }
    }
    assert_eq!(
        registry.register(
            lossy,
            &int_signature(),
            CountedLossy(Arc::clone(&child_begun))
        ),
        Admission::Accepted
    );
    let meter_bounds = route::bounds();
    let mut meter = route::root(&meter_bounds);
    let result = drive(
        registry
            .begin_call(
                host,
                vec![int(5)],
                SessionLimits::default(),
                &objects,
                meter.exec_mut(),
            )
            .unwrap(),
    )
    .expect("application");
    assert_eq!(
        completed_int(&result),
        Some(1 + 5),
        "the child's value plus the saved local"
    );
    assert_eq!(result.losses, vec![inexact_loss()], "the loss survives");
    assert_eq!(
        (begun(&relay.begun), begun(&relay.resumed)),
        (1, 2),
        "one start and one child delivery"
    );
    assert_eq!(begun(&child_begun), 1, "the child ran once");
}

/// `f(): Float32[nearest-even]` over two NaN constants, whose sum records an
/// invalid-operation loss.
fn loss_package() -> CheckedPackage {
    let qsl3309_parser_context = fsl_cst::ParserContext::new();
    let text = "language \"ix:native\" edition \"1-draft\";\n\
         profile v = \"filament.value.complete/v1\";\n\
         function f using v(): Float32[nearest-even] pure \
         { float32(bits: 0x7fc00012) + float32(bits: 0xff800021) }\n";
    let parsed = fsl_cst::parse(
        &qsl3309_parser_context,
        SourceIdentity::new("a", "u"),
        "unit.native",
        text.as_bytes(),
        fsl_cst::SyntaxLimits::default(),
    )
    .expect("S1 reads the unit");
    assert!(parsed.is_admissible(), "{:?}", parsed.diagnostics());
    let unit = fsl_forms::build_unit(&parsed).expect("S2 builds the unit");
    let mut declarations = PackageDeclarations::assemble(
        parsed.source().reference().clone(),
        "fixture".to_owned(),
        unit,
        Vec::new(),
        Vec::new(),
        &route::bounds(),
        &route::builder(route::STORAGE_BYTES),
    )
    .expect("the assembler admits the floating type");
    declarations.ieee_profile = Some(
        fsl_semantics::value::admit_ieee_profile(
            &[fsl_semantics::value::DefinitionRole::IeeeProfile.reference()],
            &[],
        )
        .unwrap(),
    );
    CheckedPackage::link(
        declarations
            .check(
                CheckMode::Linked,
                CheckingLimits::default(),
                &fsl_eval::value::S6aRewardEvaluator,
            )
            .expect("the package checks"),
    )
}

/// TC-1121 FR-403-AC-10's kernel-loss vector through the no_std entry.
pub(crate) fn no_std_kernel_loss_vector() -> Result<Evaluation, CallFailure> {
    use filament_semantic_value::supplied_stop::{SuppliedLimits, SuppliedRun};

    let package = loss_package();
    let name =
        QualifiedName::unqualified("f", &route::bounds(), &route::builder(route::STORAGE_BYTES))
            .expect("function name");
    let cancel = Cancel::new();
    let request = ExecuteRequest {
        selection: ExecuteSelection::Function {
            name,
            arguments: Vec::new(),
            environment: ObjectEnvironment::default(),
        },
        backend: ExecutionBackendChoice::Interpreter,
    };
    let limits = ExecuteLimits {
        prepare: PrepareLimits::default(),
        session: SessionLimits::default(),
    };
    let mut run = SuppliedRun::new(
        SuppliedLimits::default(),
        filament_exact::Bounds::new(route::LIMITS, cancel.clone()),
        route::builder(route::STORAGE_BYTES),
    )
    .expect("supplied run initializes");
    let actual = fsl_eval::execution::execute(
        &package,
        &request,
        &SuppliedBackends::default(),
        &limits,
        &mut route::root(&filament_exact::Bounds::new(route::LIMITS, cancel.clone())),
        &mut run,
        &cancel,
    )
    .map(|executed| executed.evaluation)?;
    let mut reference_run = SuppliedRun::new(
        SuppliedLimits::default(),
        route::bounds(),
        route::builder(route::STORAGE_BYTES),
    )
    .expect("reference supplied run initializes");
    let expected = package
        .call_supplied(
            &QualifiedName::unqualified(
                "f",
                &route::bounds(),
                &route::builder(route::STORAGE_BYTES),
            )
            .expect("function name"),
            Vec::new(),
            &ObjectEnvironment::default(),
            &mut route::root(&route::bounds()),
            &mut reference_run,
        )
        .expect("the synchronous reference runs");
    assert_eq!(
        format!("{actual:?}"),
        format!("{expected:?}"),
        "no_std/reference kernel-loss results differ"
    );
    assert_eq!(
        crate::support::family_text(&actual.outcome),
        crate::support::family_text(&expected.outcome)
    );
    Ok(actual)
}

/// FR-262-AC-8: prepared-entry execution gives the synchronous reference's
/// evaluation, including a kernel loss record, and an entry whose backend is
/// not supplied is a pre-application disposition: `execute` returns
/// `Unsupported` before any application.
#[trace("FR-262-AC-8")]
#[test]
fn a_prepared_entry_matches_the_synchronous_reference_and_an_unsupported_one_stops_before_it() {
    use filament_eval::{UnsupportedCause, UnsupportedEntry};
    use filament_semantic_value::supplied_stop::{SuppliedLimits, SuppliedRun};

    let package = loss_package();
    let name =
        QualifiedName::unqualified("f", &route::bounds(), &route::builder(route::STORAGE_BYTES))
            .unwrap();
    let objects = ObjectEnvironment::default();
    let cancel = Cancel::new();
    let run = || {
        SuppliedRun::new(
            SuppliedLimits::default(),
            route::bounds(),
            route::builder(route::STORAGE_BYTES),
        )
        .unwrap()
    };

    let reference = package
        .call_supplied(
            &name,
            Vec::new(),
            &objects,
            &mut route::root(&route::bounds()),
            &mut run(),
        )
        .expect("the synchronous reference runs");
    assert!(
        !reference.losses.is_empty(),
        "the reference records a kernel loss: {reference:?}"
    );

    let entries = [fsl_eval::execution::EntrySelection::function(name.clone())];
    let prepared = Interpreter
        .prepare(&package, &entries, &PrepareLimits::default(), &cancel)
        .expect("prepares");
    assert!(prepared.unsupported().is_empty());
    let limits = CallLimits {
        session: SessionLimits::default(),
    };
    let meter_bounds = filament_exact::Bounds::new(route::LIMITS, cancel.clone());
    let mut meter = route::root(&meter_bounds);
    let mut supplied_run = run();
    let called = prepared
        .call(PreparedCall {
            entry: &name,
            arguments: &[],
            environment: &objects,
            limits: &limits,
            ctx: &mut meter,
            run: &mut supplied_run,
            cancel: &cancel,
        })
        .expect("the prepared entry runs");
    assert_eq!(format!("{called:?}"), format!("{reference:?}"));
    assert_eq!(
        crate::support::family_text(&called.outcome),
        crate::support::family_text(&reference.outcome)
    );
    assert_eq!(called.losses, reference.losses);

    let limits = ExecuteLimits {
        prepare: PrepareLimits::default(),
        session: SessionLimits::default(),
    };
    let request = |backend| ExecuteRequest {
        selection: ExecuteSelection::Function {
            name: name.clone(),
            arguments: Vec::new(),
            environment: ObjectEnvironment::default(),
        },
        backend,
    };
    let executed = fsl_eval::execution::execute(
        &package,
        &request(ExecutionBackendChoice::Interpreter),
        &SuppliedBackends::default(),
        &limits,
        &mut route::root(&filament_exact::Bounds::new(route::LIMITS, cancel.clone())),
        &mut run(),
        &cancel,
    )
    .map(|executed| executed.evaluation)
    .expect("the interpreter executes");
    assert_eq!(format!("{executed:?}"), format!("{reference:?}"));
    assert_eq!(
        crate::support::family_text(&executed.outcome),
        crate::support::family_text(&reference.outcome)
    );
    let refused = fsl_eval::execution::execute(
        &package,
        &request(ExecutionBackendChoice::Jit),
        &SuppliedBackends::default(),
        &limits,
        &mut route::root(&filament_exact::Bounds::new(route::LIMITS, cancel.clone())),
        &mut run(),
        &cancel,
    )
    .map(|executed| executed.evaluation);
    assert_eq!(
        refused.expect_err("an unsupplied backend is not run"),
        CallFailure::Unsupported(UnsupportedEntry {
            backend: ExecutionBackendChoice::Jit,
            cause: UnsupportedCause::NotSupplied,
        })
    );
}

/// The charging relay over `keep`, with a handle cancelled with `cause`
/// after Begin when `trip` is set.
fn relay_run(trip: bool, cause: CancelCause) -> (Result<Evaluation, CallFailure>, Cancel) {
    let package = package(vec![identity_function("host"), keep()]);
    let objects = ObjectEnvironment::default();
    let (host, target) = (identity(&package, "host"), identity(&package, "keep"));
    let cancel = Cancel::new();
    let mut registry = Registry::new(Closure::new(&package));
    let relay = register_relay(&mut registry, host.clone(), target);
    let bounds = filament_exact::Bounds::new(route::LIMITS, cancel.clone());
    let mut ctx = route::root(&bounds);
    let session = registry
        .begin_call(
            host,
            vec![int(0)],
            SessionLimits::default(),
            &objects,
            ctx.exec_mut(),
        )
        .expect("admitted call");
    if trip {
        cancel.cancel(cause);
    }
    let result = drive(session);
    if !trip {
        assert_eq!(begun(&relay.begun), 1, "the body started");
    }
    (result, cancel)
}

/// FR-262-AC-10: `Begin` takes no `Cancel` argument. A handle cancelled with
/// `Deadline` after Begin ends the session with a located stopped result, not
/// `CallFailure::Cancelled`, and `tripped()` reports `Deadline`.
#[trace("FR-262-AC-10")]
#[test]
pub(crate) fn a_handle_cancelled_after_begin_is_a_located_stopped_result() {
    let (baseline, _) = relay_run(false, CancelCause::Deadline);
    assert_eq!(completed_int(baseline.as_ref().unwrap()), Some(0));

    let (stopped, cancel) = relay_run(true, CancelCause::Deadline);
    let stopped = stopped.expect("a stop is an evaluation, not CallFailure::Cancelled");
    assert!(
        matches!(
            stopped.outcome,
            FamilyOutcome::Evaluated(Outcome::Stopped(filament_exact::Stop::Cancelled {
                cause: CancelCause::Deadline
            }))
        ),
        "{stopped:?}"
    );
    assert!(stopped.location.is_some(), "the result is located");
    assert_eq!(cancel.tripped(), Some(CancelCause::Deadline));
}

/// A body that yields once with no charge, then requests `target`.
struct Yielding {
    target: NodeKey,
}

impl BodyFactory for Yielding {
    fn begin(&self) -> Box<dyn Body> {
        Box::new(YieldingBody {
            target: self.target.clone(),
            arguments: Vec::new(),
        })
    }
}

struct YieldingBody {
    target: NodeKey,
    arguments: Vec<Value>,
}

impl Body for YieldingBody {
    fn resume(
        &mut self,
        input: Resume,
        _context: &mut filament_eval::LiveContext,
        _exec: &mut filament_eval::Exec<'_>,
    ) -> Result<Transition, BodyFailure> {
        match input {
            Resume::Start(arguments) => {
                self.arguments = arguments;
                Ok(Transition::Continue)
            }
            Resume::Again => Ok(Transition::Call(filament_eval::ChildRequest {
                callee: self.target.clone(),
                arguments: self.arguments.route_copy(),
                site: call_site(),
            })),
            Resume::Child(child) => Ok(Transition::Done(*child)),
        }
    }
}

/// FR-262-AC-10, third clause: when the caller cancels between two steps and
/// the next transition has no poll point, that transition runs and the session
/// observes the cancellation at the next poll point.
#[trace("FR-262-AC-10")]
#[test]
pub(crate) fn a_chargeless_transition_runs_after_a_cancellation_and_the_next_charge_ends_the_session(
) {
    let package = package(vec![identity_function("host"), keep()]);
    let objects = ObjectEnvironment::default();
    let (host, target) = (identity(&package, "host"), identity(&package, "keep"));
    let mut registry = Registry::new(Closure::new(&package));
    assert_eq!(
        registry.register(host.clone(), &int_signature(), Yielding { target }),
        Admission::Accepted
    );
    let cancel = Cancel::new();
    let meter_bounds = filament_exact::Bounds::new(route::LIMITS, cancel.clone());
    let mut meter = route::root(&meter_bounds);
    let session = registry
        .begin_call(
            host,
            vec![int(2)],
            SessionLimits::default(),
            &objects,
            meter.exec_mut(),
        )
        .unwrap();
    cancel.cancel(CancelCause::Deadline);
    // Entering the host is not a dispatch and has no poll point: it runs. A
    // later child request is admitted under the handle, so it has one.
    let Progress::Runnable(session) = session.step() else {
        panic!("a transition with no poll point runs after the cancellation");
    };
    // The host's first dispatch polls the handle.
    let Progress::Terminal(Ok(denied)) = session.step() else {
        panic!("expected the stopped result at the host's first dispatch");
    };
    assert!(
        matches!(
            &denied.outcome,
            FamilyOutcome::Evaluated(Outcome::Stopped(filament_exact::Stop::Cancelled {
                cause: CancelCause::Deadline
            }))
        ),
        "{denied:?}"
    );
    assert_eq!(cancel.tripped(), Some(CancelCause::Deadline));
}

/// FR-262-AC-13: `Begin` of an own callable and of an imported dependency
/// callable takes each one's checked body root location from the graph that
/// declares it. After a successful Begin, a handle cancelled before the first
/// call returns a stopped evaluation at exactly that location.
#[trace("FR-262-AC-13")]
#[test]
fn a_denied_root_call_is_located_at_the_declaring_graphs_body_root() {
    let dependency = Arc::new(located_dependency());
    let g = identity(&dependency, "g");
    let graph = declarations(vec![f()])
        .check(
            CheckMode::Linked,
            CheckingLimits::default(),
            &fsl_eval::value::S6aRewardEvaluator,
        )
        .unwrap();
    let root = fsl_package::link_with(
        graph,
        vec![Import {
            identity: LibraryName::new("lib.g").unwrap(),
            package: Arc::clone(&dependency),
        }],
        fsl_package::EmitLimits::fixture(),
    )
    .expect("the dependency links");
    let f_key = identity(&root, "f");
    let own_root = root
        .checked()
        .functions()
        .function_by_identity(&f_key.clone())
        .expect("f is declared")
        .body()
        .location()
        .clone();
    let imported_root = dependency
        .checked()
        .functions()
        .function_by_identity(&g.clone())
        .expect("g is declared")
        .body()
        .location()
        .clone();
    let objects = ObjectEnvironment::default();

    for (callable, arguments, expected) in [
        (f_key, vec![int(3)], own_root),
        (g, Vec::new(), imported_root),
    ] {
        // Cancelled after Begin, before the first call charge.
        let mut registry = Registry::new(Closure::new(&root));
        let cancel = Cancel::new();
        let meter_bounds = filament_exact::Bounds::new(route::LIMITS, cancel.clone());
        let mut meter = route::root(&meter_bounds);
        let session = registry
            .begin_call(
                callable.clone(),
                arguments.route_copy(),
                SessionLimits::default(),
                &objects,
                meter.exec_mut(),
            )
            .expect("admitted root");
        cancel.cancel(CancelCause::Requested);
        let result = session.run().expect("a stop is an evaluation");
        assert_eq!(result.location, Some(expected));
        assert!(
            matches!(
                &result.outcome,
                FamilyOutcome::Evaluated(Outcome::Stopped(filament_exact::Stop::Cancelled {
                    cause: CancelCause::Requested
                }))
            ),
            "{result:?}"
        );
        assert_eq!(cancel.tripped(), Some(CancelCause::Requested));
    }
    assert_ne!(
        root.checked()
            .functions()
            .function_by_identity(&identity(&root, "f"))
            .unwrap()
            .body()
            .location(),
        dependency
            .checked()
            .functions()
            .function_by_identity(&identity(&dependency, "g"))
            .unwrap()
            .body()
            .location(),
        "the two roots are distinguished by their declaring graph"
    );
}

/// FR-262-AC-13: an admitted root call without a body location is a typed
/// adapter fault before registry sealing or any meter charge.
#[trace("FR-262-AC-13")]
#[test]
fn an_admitted_root_without_a_call_site_is_a_fault_before_work() {
    let package = package(vec![identity_function("root")]);
    let callable = identity(&package, "root");
    let mut registry = Registry::new(MissingRoot(Closure::new(&package)));
    let meter_bounds = route::bounds();
    let mut meter = route::root(&meter_bounds);
    let failure = match registry.begin_call(
        callable,
        vec![int(3)],
        SessionLimits::default(),
        &ObjectEnvironment::default(),
        meter.exec_mut(),
    ) {
        Ok(_) => panic!("an admitted callable without a body root is an invariant fault"),
        Err(failure) => failure,
    };
    let CallFailure::Fault(fault) = failure else {
        panic!("expected a typed internal fault, got {failure:?}");
    };
    assert_eq!(fault.stage(), "filament-eval");
    assert_eq!(fault.invariant(), "root-call-site-absent");
    assert!(!registry.is_sealed());
}

/// FR-276-AC-6: the `count` function from FR-262-AC-1 is called with `3`
/// through both lifecycle entry points after the same caller-owned handle is
/// cancelled. A call cancelled before admission, and `execute`, return the
/// cancellation and no value; `call_supplied` under a live run observes the
/// same context handle as the located stopped result.
#[trace("TC-757", "FR-276-AC-6")]
#[test]
fn a_pre_cancelled_handle_stops_count_call_and_execute_before_the_first_charge() {
    let count = FunctionDeclaration::new(
        "count",
        vec![("n".to_owned(), form(&range(0, 1_000_000)))],
        form(&ValueType::Integer),
        Some(Expression::name("n".to_owned())),
        Expression::if_then_else(
            Expression::binary(
                BinaryOperator::Equal,
                Expression::name("n".to_owned()),
                Expression::integer(0_i64),
            ),
            Expression::integer(0_i64),
            Expression::binary(
                BinaryOperator::Add,
                Expression::call(
                    "count".to_owned(),
                    vec![Expression::binary(
                        BinaryOperator::Subtract,
                        Expression::name("n".to_owned()),
                        Expression::integer(1_i64),
                    )],
                ),
                Expression::integer(1_i64),
            ),
        ),
    );
    let package = package(vec![count]);
    let name = QualifiedName::unqualified(
        "count",
        &route::bounds(),
        &route::builder(route::STORAGE_BYTES),
    )
    .expect("the function name is valid");
    let objects = ObjectEnvironment::default();
    let cancel = Cancel::new();
    cancel.cancel(CancelCause::Requested);

    let meter_bounds = filament_exact::Bounds::new(route::LIMITS, cancel.clone());
    let mut meter = route::root(&meter_bounds);
    assert_eq!(
        package
            .call(&name, vec![int(3)], &objects, &mut meter)
            .expect_err("a call cancelled before admission has no value"),
        CallFailure::Cancelled(CancelCause::Requested)
    );
    let mut live_run = filament_semantic_value::supplied_stop::SuppliedRun::new(
        filament_semantic_value::supplied_stop::SuppliedLimits::default(),
        route::bounds(),
        route::builder(route::STORAGE_BYTES),
    )
    .expect("the supplied run initializes");
    let called = package
        .call_supplied(&name, vec![int(3)], &objects, &mut meter, &mut live_run)
        .expect("a stopped call is returned as an evaluation");
    assert!(
        matches!(
            &called.outcome,
            FamilyOutcome::Evaluated(Outcome::Stopped(filament_exact::Stop::Cancelled {
                cause: CancelCause::Requested
            }))
        ),
        "{called:?}"
    );
    assert!(called.location.is_some(), "the stop is located");
    assert_eq!(cancel.tripped(), Some(CancelCause::Requested));

    let limits = ExecuteLimits {
        prepare: PrepareLimits::default(),
        session: SessionLimits::default(),
    };
    let request = ExecuteRequest {
        selection: ExecuteSelection::Function {
            name,
            arguments: vec![int(3)],
            environment: objects,
        },
        backend: ExecutionBackendChoice::Interpreter,
    };
    let mut run = filament_semantic_value::supplied_stop::SuppliedRun::new(
        filament_semantic_value::supplied_stop::SuppliedLimits::default(),
        filament_exact::Bounds::new(route::LIMITS, cancel.clone()),
        route::builder(route::STORAGE_BYTES),
    )
    .expect("the supplied run initializes");
    let executed = fsl_eval::execution::execute(
        &package,
        &request,
        &SuppliedBackends::default(),
        &limits,
        &mut meter,
        &mut run,
        &cancel,
    )
    .map(|executed| executed.evaluation);
    assert_eq!(
        executed.expect_err("a cancelled execute has no value"),
        CallFailure::Cancelled(CancelCause::Requested)
    );
    assert_eq!(cancel.tripped(), Some(CancelCause::Requested));
}
