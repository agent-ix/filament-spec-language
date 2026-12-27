// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-401: the std reference adapter. It implements `filament-eval`'s
//! [`CheckedClosure`] contract over [`CheckedPackage`] and
//! [`ObjectEnvironment`], so [`CheckedPackageEvaluation::call`] and
//! [`CheckedPackageEvaluation::evaluate`] drive one `filament-eval` session to
//! terminal, with the results and input refusals they had before.
//!
//! # Ownership
//!
//! [`PackageClosure`] is generic over how it holds the package and the
//! checked expression, through [`Deref`]: the synchronous entry points pass
//! plain references, and a caller that needs a registry to outlive the
//! package borrow passes an [`std::sync::Arc`] (a [`CheckedPackage`] is
//! `Arc`-shared by its dependency closure already). The suspended frame
//! holds no borrow of the package: it holds the admitted arguments and the
//! callable's identity, and re-reads the package when it runs.
//!
//! # Granularity
//!
//! The reference evaluator keeps its calls on its own explicit task stack
//! (`Machine`), and that stack borrows the checked graph, so it cannot be
//! suspended between two of its own steps without a self-referential
//! frame. One interpreted frame therefore runs to its terminal evaluation in
//! a single transition, and never returns a child request. A host body
//! registered for a callable is reached from the root application and from
//! a host body's child request. An interpreted body's own call to such a
//! callable still runs the interpreted body: FR-401-AC-8 binds the evaluator
//! that implements the `filament-eval` advance contract, and the std reference
//! `Machine` behind this adapter (retired at S9) is outside it. The
//! steppable `no_std` evaluator (IR-590, S6) is where AC-8 is exercised.

use filament_checked::model::expression::ExpressionRecord;
use std::collections::BTreeSet;
use std::marker::PhantomData;
use std::ops::Deref;
use std::sync::atomic::{AtomicU64, Ordering};
use std::sync::Arc;

use filament_eval::{
    BindFailure, BodyFailure, CheckedClosure, Evaluation, Exec, LiveContext, RequestRefusal,
    SessionLimits, Signature, Transition,
};
use filament_exact::{NodeKey, Value, ValueType};
use filament_semantic_value::call::InputRefusal;
use filament_semantic_value::catalog::InternalFault;
use filament_semantic_value::declaration::EnvironmentError;
use filament_semantic_value::location::ExpressionLocation as Location;
use fsl_semantics::model::object_environment::ObjectEnvironment;

use super::evaluate::Machine;
use super::family::EvaluationEnv;
use super::s6a::S6aFamilyKind;
use super::{admit_arguments_under, evaluate_declaration, EvaluationTarget};
use crate::context::EvalContext;
use filament_eval::CallFailure;
use fsl_package_base::CheckedPackage;

/// The reference [`CheckedClosure`] over one checked package and its
/// dependency closure.
///
/// The admitted callables are the functions of the package's checked graph
/// and of its dependency closure that are callable by name, each identified
/// by its minted [`NodeKey`], with the parameter and result types the
/// package records. An FR-151 synthesized dispatch candidate is not callable
/// by name and is not admitted.
///
/// `P` is how the package is held and `X` how a checked expression is
/// held, each through [`Deref`] (see the module documentation); `X` is a
/// cheap handle (a reference or an `Arc`), cloned into the frame.
pub struct PackageClosure<P, X> {
    package: P,
    /// Whether the caller already admitted its arguments (under its own
    /// supplied-value run), so `Begin` admits nothing more.
    pre_admitted: bool,
    /// The evaluator bound for direct package-adapter entry points. During a
    /// scheduler transition, the S6a machine also receives that transition's
    /// `LiveContext` clone so nested calls share the scheduler's count.
    session_limits: SessionLimits,
    /// Optional high-water sink used by checked-package convenience callers.
    peak_live_occurrences: Option<Arc<AtomicU64>>,
    expression: PhantomData<fn() -> X>,
}

impl<P, X> PackageClosure<P, X>
where
    P: Deref<Target = CheckedPackage>,
{
    /// A closure whose `Begin` admits arguments itself, under the default
    /// supplied-value limits.
    pub const fn new(package: P) -> Self {
        Self {
            package,
            pre_admitted: false,
            session_limits: SessionLimits {
                live_occurrences: fsl_foundation::setting::DEFAULT_LIVE_OCCURRENCES,
                held: 0,
                held_frames: 0,
            },
            peak_live_occurrences: None,
            expression: PhantomData,
        }
    }

    /// A closure configured with the call-stack bound supplied by its caller.
    pub const fn new_with_session_limits(package: P, session_limits: SessionLimits) -> Self {
        Self {
            package,
            pre_admitted: false,
            session_limits,
            peak_live_occurrences: None,
            expression: PhantomData,
        }
    }

    /// A closure for a caller that supplied the arguments and session bound.
    pub(super) fn pre_admitted_with_session_limits(
        package: P,
        session_limits: SessionLimits,
        peak_live_occurrences: Arc<AtomicU64>,
    ) -> Self {
        Self {
            package,
            pre_admitted: true,
            session_limits,
            peak_live_occurrences: Some(peak_live_occurrences),
            expression: PhantomData,
        }
    }

    /// The package that declares `identity` as a function callable by name:
    /// this one, or the first of its dependency closure that does.
    fn declaring(&self, identity: NodeKey) -> Option<&CheckedPackage> {
        let mut pending = vec![&*self.package];
        let mut seen: BTreeSet<*const CheckedPackage> = BTreeSet::new();
        while let Some(package) = pending.pop() {
            if !seen.insert(std::ptr::from_ref(package)) {
                continue;
            }
            if package
                .checked()
                .functions()
                .callable_by_identity(&identity)
                .is_some()
            {
                return Some(package);
            }
            pending.extend(package.dependencies().values().map(|d| &**d));
        }
        None
    }

    fn admit(
        &self,
        parameters: &[(String, ValueType)],
        arguments: &[Value],
        environment: &ObjectEnvironment,
        exec: &Exec<'_>,
    ) -> Result<(), CallFailure> {
        // The execution's own handle is the session's: a handle cancelled
        // before `Begin` ends it as `Cancelled`, before any dispatch.
        admit_arguments_under(
            parameters,
            arguments,
            environment,
            self.package.checked().scope().types(),
            exec.bounds(),
            exec.builder(),
        )
    }
}

/// The saved state of the reference adapter's one interpreted frame.
pub struct PackageTask<X>(Frame<X>);

enum Frame<X> {
    /// An admitted application of a callable.
    Call {
        callable: NodeKey,
        arguments: Vec<Value>,
    },
    /// An admitted checked expression.
    Expression {
        expression: X,
        parameters: Vec<Value>,
    },
    /// The frame ran; nothing remains to resume.
    Finished,
}

impl<P, X> CheckedClosure for PackageClosure<P, X>
where
    P: Deref<Target = CheckedPackage>,
    X: Deref<Target = ExpressionRecord> + Clone + Send,
{
    type Expression = X;
    type Environment = ObjectEnvironment;
    type Task = PackageTask<X>;

    fn admits_signature(&self, callable: &NodeKey, expected: &Signature) -> Option<bool> {
        let package = self.declaring(callable.clone())?;
        let function = package
            .checked()
            .functions()
            .callable_by_identity(callable)?;
        let parameters = function.parameters();
        Some(
            parameters.len() == expected.parameters().len()
                && parameters
                    .iter()
                    .zip(expected.parameters())
                    .all(|((_, declared), given)| declared == given)
                && function.result() == expected.result(),
        )
    }

    fn root_call_site(&self, callable: &NodeKey) -> Option<Location> {
        let package = self.declaring(callable.clone())?;
        Some(
            package
                .checked()
                .functions()
                .function_by_identity(callable)?
                .body()
                .location()
                .clone(),
        )
    }

    fn admit_call(
        &self,
        callable: &NodeKey,
        arguments: &[Value],
        environment: &ObjectEnvironment,
        exec: &Exec<'_>,
    ) -> Result<(), CallFailure> {
        let package = self
            .declaring(callable.clone())
            .ok_or_else(|| unknown_callable(callable, exec))?;
        if self.pre_admitted {
            return Ok(());
        }
        let function = package
            .checked()
            .functions()
            .callable_by_identity(callable)
            .ok_or_else(|| unknown_callable(callable, exec))?;
        self.admit(function.parameters(), arguments, environment, exec)
    }

    fn admit_request(
        &self,
        callable: &NodeKey,
        arguments: &[Value],
        environment: &ObjectEnvironment,
        exec: &Exec<'_>,
    ) -> Result<(), RequestRefusal> {
        let function = self
            .declaring(callable.clone())
            .and_then(|package| package.checked().functions().callable_by_identity(callable))
            .ok_or(RequestRefusal::NotAdmitted)?;
        if function.parameters().len() != arguments.len() {
            return Err(RequestRefusal::NotAdmitted);
        }
        let types = self
            .declaring(callable.clone())
            .ok_or(RequestRefusal::NotAdmitted)?
            .checked()
            .scope()
            .types();
        for ((_, value_type), argument) in function.parameters().iter().zip(arguments) {
            let member = match (value_type, argument) {
                // `Population<T>[N]` is admitted by its resolved binding's
                // declared maximum (FR-089-AC-5), as `admit_arguments` does.
                (ValueType::Population(maximum), Value::Population(id)) => environment
                    .resolve_population(id.clone())
                    .is_some_and(|binding| binding.declared_maximum() == *maximum),
                _ => types
                    .admits(value_type, argument, exec.bounds(), exec.builder())
                    .map_err(|error| match error {
                        EnvironmentError::Stopped(stop) => RequestRefusal::Stopped { stop },
                        EnvironmentError::Failure(failure) => RequestRefusal::Environment(failure),
                    })?,
            };
            if !member {
                return Err(RequestRefusal::NotAdmitted);
            }
        }
        Ok(())
    }

    fn admit_expression(
        &self,
        expression: &X,
        parameters: &[Value],
        environment: &ObjectEnvironment,
        exec: &Exec<'_>,
    ) -> Result<(), CallFailure> {
        if self.pre_admitted {
            return Ok(());
        }
        self.admit(
            expression.term().parameters(),
            parameters,
            environment,
            exec,
        )
    }

    fn bind_call(
        &self,
        callable: &NodeKey,
        arguments: Vec<Value>,
        _environment: &ObjectEnvironment,
    ) -> Result<Self::Task, InternalFault> {
        Ok(PackageTask(Frame::Call {
            callable: callable.clone(),
            arguments,
        }))
    }

    fn bind_expression(
        &self,
        expression: &X,
        parameters: Vec<Value>,
        _environment: &ObjectEnvironment,
        _exec: &Exec<'_>,
    ) -> Result<Self::Task, BindFailure> {
        Ok(PackageTask(Frame::Expression {
            expression: expression.clone(),
            parameters,
        }))
    }

    fn advance(
        &self,
        task: &mut Self::Task,
        delivered: Option<Evaluation>,
        context: &mut LiveContext,
        environment: &ObjectEnvironment,
        exec: &mut Exec<'_>,
    ) -> Result<Transition, BodyFailure> {
        if delivered.is_some() {
            return Err(InternalFault::new(
                "S6a",
                "reference-adapter-frame-never-requests-a-child",
            )
            .into());
        }
        // The session's own step counter and frame stack are the context's.
        EvalContext::lend(exec, SESSION_SETTINGS, self.session_limits.live_occurrences, |ctx| {
            match std::mem::replace(&mut task.0, Frame::Finished) {
                Frame::Call {
                    callable,
                    arguments,
                } => {
                    let package = self.declaring(callable.clone()).ok_or_else(|| {
                        InternalFault::new("S6a", "checked-identity-not-resolved-by-package")
                    })?;
                    // The session already took this application's dispatch.
                    let mut env = EvaluationEnv::with_live_context(
                        package,
                        environment,
                        arguments,
                        self.session_limits,
                        context.clone(),
                    );
                    let mut evaluation = evaluate_declaration(
                        S6aFamilyKind::Value,
                        &callable,
                        EvaluationTarget::Value(&mut env),
                        ctx,
                    )?;
                    if let Some(peak) = self.peak_live_occurrences.as_ref() {
                        peak.fetch_max(env.peak_live_occurrences, Ordering::Relaxed);
                    }
                    context.reach(env.peak_live_occurrences);
                    evaluation.peak_live_occurrences = env.peak_live_occurrences;
                    Ok(Transition::Done(evaluation))
                }
                Frame::Expression {
                    expression,
                    parameters,
                } => {
                    let graph = self.package.checked();
                    let evaluator_expression = expression.term();
                    let evaluator_formed_units = evaluator_expression.formed_units();
                    let mut machine = Machine::new(
                        graph.scope(),
                        graph,
                        Some(self.package.clock_declaration_table()),
                        environment,
                        &mut *ctx,
                        graph.dispatch_tables(),
                    )
                    .with_session_limits(self.session_limits)
                    .with_live_context(context.clone())
                    .with_formed_units(evaluator_formed_units);
                    if let Some(peak) = self.peak_live_occurrences.as_ref() {
                        machine = machine.with_peak_live_occurrences_sink(Arc::clone(peak));
                    }
                    let evaluation = machine.run_expression(
                        evaluator_expression.body().root(),
                        evaluator_expression.slots(),
                        parameters,
                    )?;
                    context.reach(evaluation.peak_live_occurrences);
                    Ok(Transition::Done(evaluation))
                }
                Frame::Finished => Err(InternalFault::new(
                    "S6a",
                    "reference-adapter-frame-resumed-after-it-ran",
                )
                .into()),
            }
        })
    }
}

/// The `storage.*` settings a nested evaluation's storage stops name.
const SESSION_SETTINGS: crate::context::StorageSettings = crate::context::StorageSettings {
    builder: "storage.builder_bytes",
    pending: "storage.session_bytes",
};

/// The refusal that names a callable no checked closure declares, spelled
/// as the identity's canonical node text under the execution's bounds; a
/// stop rendering it is returned unchanged.
fn unknown_callable(identity: &NodeKey, exec: &Exec<'_>) -> CallFailure {
    match identity.to_identity_text(exec.bounds(), exec.builder()) {
        Ok(text) => InputRefusal::UnknownFunction(text.as_str().to_owned()).into(),
        Err(stop) => super::bare::package_stop(stop),
    }
}
