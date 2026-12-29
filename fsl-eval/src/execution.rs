// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-279, FR-294, FR-296 (ADR-029 EB-1 to EB-3, EB-8): the execution-backend
//! seam, the interpreter backend and `execute`.
//!
//! Every backend is an [`ExecutionBackend`]. It prepares the selected
//! functions, clauses or expressions from a [`CheckedPackage`], the only
//! input a backend admits, and the prepared value runs them. An entry a backend cannot run is recorded
//! beside the prepared value as unsupported, for that entry only. The
//! interpreter is the reference: it accepts every entry S6a accepts and runs
//! S6a, and replay runs only through it.
//!
//! # Checked input only (FR-294-AC-2)
//!
//! `prepare` takes a [`CheckedPackage`], which only S4 constructs. Package
//! bytes and unchecked input do not compile:
//!
//! ```compile_fail,E0308
//! use fsl_eval::execution::{ExecutionBackend, Interpreter, PrepareLimits};
//! use filament_exact::Cancel;
//! fn bytes(backend: Interpreter, cancel: &Cancel) {
//!     let _ = backend.prepare(&b"package bytes"[..], &[], &PrepareLimits::default(), cancel);
//! }
//! ```
//!
//! A parsed source does not compile either:
//!
//! ```compile_fail,E0308
//! use fsl_cst::ParsedSource;
//! use fsl_eval::execution::{ExecutionBackend, Interpreter, PrepareLimits};
//! use filament_exact::Cancel;
//! fn parsed(backend: Interpreter, source: &ParsedSource, cancel: &Cancel) {
//!     let _ = backend.prepare(source, &[], &PrepareLimits::default(), cancel);
//! }
//! ```
//!
//! Nor does an unchecked expression:
//!
//! ```compile_fail,E0308
//! use fsl_eval::execution::{ExecutionBackend, Interpreter, PrepareLimits};
//! use fsl_forms::Expression;
//! use filament_exact::Cancel;
//! fn unchecked(backend: Interpreter, expression: &Expression, cancel: &Cancel) {
//!     let _ = backend.prepare(expression, &[], &PrepareLimits::default(), cancel);
//! }
//! ```
//!
//! The control passes a checked package and compiles:
//!
//! ```
//! use fsl_eval::execution::{ExecutionBackend, Interpreter, PrepareLimits};
//! use fsl_package_base::CheckedPackage;
//! use filament_exact::Cancel;
//! fn checked(backend: Interpreter, package: &CheckedPackage, cancel: &Cancel) {
//!     let _ = backend.prepare(package, &[], &PrepareLimits::default(), cancel);
//! }
//! ```
//!
//! A clause entry takes the clause's name and the `AdmittedObservations`
//! FR-106 admitted for it, the inputs of S6a's `evaluate_clause`. `execute`
//! does not compile, select or admit; `fsl_replay::spine::run_clause` is the
//! reference pipeline that does and calls `evaluate_clause` itself, so clause
//! execution has one evaluator and two callers. An expression entry takes a
//! checked expression, its parameter values and its `ObjectEnvironment`.
//!
//! `ExecuteLimits` has no `Default`, because the caller states the prepare
//! and evaluator-session bounds. The caller supplies the live
//! `&mut EvalContext` to `execute` separately.
//!
//! ```compile_fail,E0063
//! use fsl_eval::execution::ExecuteLimits;
//! fn limits() -> ExecuteLimits {
//!     ExecuteLimits {
//!         prepare: Default::default(),
//!     }
//! }
//! ```
//!
//! ```compile_fail,E0277
//! use fsl_eval::execution::ExecuteLimits;
//! fn limits() -> ExecuteLimits {
//!     ExecuteLimits { ..Default::default() }
//! }
//! ```
//!
//! The control supplies the live execution context explicitly:
//!
//! ```
//! use fsl_eval::execution::{ExecuteLimits, PrepareLimits};
//! use filament_eval::SessionLimits;
//! fn limits() -> ExecuteLimits {
//!     ExecuteLimits {
//!         prepare: PrepareLimits::default(),
//!         session: SessionLimits::default(),
//!     }
//! }
//! ```
//!
//! `ExecutionBackend::Prepared` is a generic associated type because a
//! prepared value borrows the package it was prepared from; the interpreter
//! is that case.

use filament_checked::model::expression::ExpressionRecord;
use std::collections::BTreeSet;
use std::sync::Arc;

use filament_eval::{
    CallFailure, Evaluation, ExecutionBackendChoice, PrepareLimitReached, PrepareSetting,
    SessionLimits, UnsupportedCause, UnsupportedEntry,
};
use filament_exact::{Cancel, CancelCause, NodeKey, Stop, Value};
use filament_semantic_value::catalog::InternalFault;
use filament_semantic_value::supplied_stop::SuppliedRun;
use fsl_foundation::diagnostic::LimitExceeded;
use fsl_foundation::{Setting, SettingLimits};
use fsl_package_base::CheckedPackage;
use fsl_semantics::model::object_environment::ObjectEnvironment;
use fsl_semantics::model::observation::AdmittedObservations;
use ix_trace_rs::implements;

use crate::context::EvalContext;
use crate::value::{CheckedPackageEvaluation, ClauseEvaluation};
use fsl_foundation::QualifiedName;

pub mod coverage;
/// Bounded sampled-walk execution inside the native simulator.
pub mod walk;

/// One typed value-family operation listed by a backend's coverage (FR-560).
#[derive(Clone, Debug, Eq, PartialEq, Ord, PartialOrd)]
pub struct CoverageOperation {
    /// The typed operator.
    pub operator: CoverageOperator,
    /// The named value types of the operation's operands, in source order.
    pub operand_types: Vec<CoverageValueType>,
    /// The named result type.
    pub result_type: CoverageValueType,
}

/// Value-family operation names the coverage set can distinguish (FR-560).
#[derive(Clone, Debug, Eq, PartialEq, Ord, PartialOrd)]
pub enum CoverageOperator {
    /// Addition.
    Add,
    /// Subtraction.
    Subtract,
    /// Multiplication.
    Multiply,
    /// Negation.
    Negate,
    /// Integer division.
    Divide,
    /// Integer remainder.
    Remainder,
    /// Euclidean modulus.
    Modulo,
    /// Exact division.
    ExactDivide,
    /// Comparison.
    Less,
    /// Less-than or equal comparison.
    LessOrEqual,
    /// Greater-than comparison.
    Greater,
    /// Greater-than or equal comparison.
    GreaterOrEqual,
    /// Equality.
    Equal,
    /// Inequality.
    NotEqual,
    /// Boolean conjunction.
    And,
    /// Boolean disjunction.
    Or,
    /// Boolean implication.
    Implies,
    /// Boolean negation.
    Not,
    /// A future or otherwise unclassified operator.
    Other(String),
}

/// The value-type categories a backend coverage can name (FR-560).
#[derive(Clone, Debug, Eq, PartialEq, Ord, PartialOrd)]
pub enum CoverageValueType {
    /// Boolean values.
    Boolean,
    /// Integer values, bounded or unbounded.
    Integer,
    /// Rational values.
    Rational,
    /// Decimal values.
    Decimal,
    /// Text values.
    Text,
    /// Record values, distinct from sum/union values.
    Record,
    /// Tuple values, distinct from record and sum/union values.
    Tuple,
    /// Collection values.
    Collection,
    /// Object references, represented as opaque exact-value handles.
    Reference,
    /// Sum/union values, which are outside the FR-560 floor.
    Union,
    /// A composite whose checked declaration kind could not be classified.
    Composite,
    /// Timestamp values, outside the FR-560 floor.
    Timestamp,
    /// A future or otherwise unclassified checked value type.
    Other(String),
}

/// The typed construct set a backend claims it translates (FR-560).
///
/// Forms use their ADR-012 names. Value types and operations use the typed
/// vocabulary below; a union never aliases the record category.
#[derive(Clone, Debug, Default, Eq, PartialEq)]
pub struct BackendCoverage {
    /// Expression forms the backend translates.
    pub expression_forms: BTreeSet<String>,
    /// Checked value types the backend represents.
    pub value_types: BTreeSet<CoverageValueType>,
    /// Operations the backend translates over the listed value types.
    pub operations: BTreeSet<CoverageOperation>,
}

impl BackendCoverage {
    /// Whether the coverage lists the expression form `name`.
    #[must_use]
    pub fn contains_form(&self, name: &str) -> bool {
        self.expression_forms.contains(name)
    }
}

/// FR-294: the translation work and generated code size one `prepare` may
/// use, the FR-255 settings `prepare.compile_steps` and
/// `prepare.code_bytes`. Each bound is used as given, including zero. The
/// interpreter translates nothing and retains no generated code.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct PrepareLimits {
    /// Checked node visits one `prepare` may perform.
    pub compile_steps: u64,
    /// Generated code bytes one `prepare` may keep.
    pub code_bytes: u64,
}

impl PrepareLimits {
    /// The published defaults (FR-294).
    pub const DEFAULT: Self = Self {
        compile_steps: 16_777_216,
        code_bytes: 67_108_864,
    };
}

impl Default for PrepareLimits {
    fn default() -> Self {
        Self::DEFAULT
    }
}

impl SettingLimits for PrepareLimits {
    fn bounds(&self) -> Vec<(Setting, u64)> {
        vec![
            (Setting::PrepareCompileSteps, self.compile_steps),
            (Setting::PrepareCodeBytes, self.code_bytes),
        ]
    }

    fn set_bound(&mut self, setting: Setting, bound: u64) -> bool {
        match setting {
            Setting::PrepareCompileSteps => self.compile_steps = bound,
            Setting::PrepareCodeBytes => self.code_bytes = bound,
            _ => return false,
        }
        true
    }
}

/// What kind of entry an [`EntrySelection`] names.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum EntryKind {
    /// A checked function.
    Function,
    /// A checked state clause.
    Clause,
    /// A checked standalone expression.
    Expression,
}

/// Which namespace a named entry is looked up in.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum NamedEntryKind {
    /// A checked function.
    Function,
    /// A checked state clause.
    Clause,
}

/// One entry to prepare: a checked function, state clause or expression.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum EntrySelection {
    /// A checked function or state clause. The kind and the name together
    /// identify it; the name alone does not (FR-088-AC-6).
    Named {
        /// Whether `name` is a function or a clause.
        kind: NamedEntryKind,
        /// The entry's name.
        name: QualifiedName,
    },
    /// A checked expression, identified by its root node when the graph
    /// admits a key for it. Inline expressions without a key are still a
    /// selectable entry.
    Expression {
        /// The checked expression's root node key, if it has one.
        root: Option<NodeKey>,
    },
}

impl EntrySelection {
    /// The checked function `name`.
    #[must_use]
    pub const fn function(name: QualifiedName) -> Self {
        Self::Named {
            kind: NamedEntryKind::Function,
            name,
        }
    }

    /// The checked state clause `name`.
    #[must_use]
    pub const fn clause(name: QualifiedName) -> Self {
        Self::Named {
            kind: NamedEntryKind::Clause,
            name,
        }
    }

    /// The checked expression rooted at `root`, when its graph admits a key.
    #[must_use]
    #[implements("FR-279-AC-6")]
    pub const fn expression(root: Option<NodeKey>) -> Self {
        Self::Expression { root }
    }

    /// The kind of selected entry.
    #[must_use]
    pub const fn kind(&self) -> EntryKind {
        match self {
            Self::Named {
                kind: NamedEntryKind::Function,
                ..
            } => EntryKind::Function,
            Self::Named {
                kind: NamedEntryKind::Clause,
                ..
            } => EntryKind::Clause,
            Self::Expression { .. } => EntryKind::Expression,
        }
    }

    /// The entry name for named functions and clauses.
    #[must_use]
    pub const fn name(&self) -> Option<&QualifiedName> {
        match self {
            Self::Named { name, .. } => Some(name),
            Self::Expression { .. } => None,
        }
    }
}

/// Why `prepare` stopped. It fails the whole `prepare`; there is no
/// per-entry variant (an unsupported entry is recorded, not failed).
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum PrepareFailure {
    /// A `PrepareLimits` bound was reached.
    Limit(LimitExceeded),
    /// The caller's handle was cancelled.
    Cancelled(CancelCause),
    /// A backend invariant broke.
    Fault(InternalFault),
    /// A bounded read or copy during preparation stopped.
    Stopped(Stop),
}

impl From<Stop> for PrepareFailure {
    fn from(stop: Stop) -> Self {
        Self::Stopped(stop)
    }
}

/// The limits one `call` runs under.
#[derive(Clone, Copy, Debug)]
pub struct CallLimits {
    /// The evaluator session's live-occurrence bound (NFR-130).
    pub session: SessionLimits,
}

/// Inputs for one prepared function call.
pub struct PreparedCall<'a, 'b> {
    /// The selected function name.
    pub entry: &'a QualifiedName,
    /// Arguments supplied by the caller.
    pub arguments: &'a [Value],
    /// The admitted object environment.
    pub environment: &'a ObjectEnvironment,
    /// Session limits for this call.
    pub limits: &'a CallLimits,
    /// The execution context of the route the call belongs to.
    pub ctx: &'a mut EvalContext<'b>,
    /// The caller's cumulative supplied-value run.
    pub run: &'a mut SuppliedRun,
    /// The cancellation handle shared with the caller.
    pub cancel: &'a Cancel,
}

/// The prepared entries of one `prepare`.
pub trait PreparedEntries {
    /// The selected entries the backend did not prepare, in selection order,
    /// each with its cause.
    fn unsupported(&self) -> &[(EntrySelection, UnsupportedEntry)];

    /// Call the function `entry` with the contract of
    /// [`CheckedPackageEvaluation::call_supplied`] under the caller's existing
    /// supplied-value `run`, over the route's execution context `ctx`
    /// and bounded by `limits.session`. An entry listed
    /// by [`Self::unsupported`] returns [`CallFailure::Unsupported`] with its
    /// [`UnsupportedEntry`].
    ///
    fn call(&self, request: PreparedCall<'_, '_>) -> Result<Evaluation, CallFailure>;

    /// Evaluate the state clause `clause` over `input` with the contract of
    /// [`CheckedPackageEvaluation::evaluate_clause`], over
    /// the caller's existing `ctx`, and return that evaluation's `evaluation` member. The
    /// input is already admitted, so no supplied-value phase applies. A
    /// clause listed by [`Self::unsupported`] returns
    /// [`CallFailure::Unsupported`] with its [`UnsupportedEntry`].
    fn evaluate(
        &self,
        clause: &QualifiedName,
        input: &AdmittedObservations,
        limits: &CallLimits,
        ctx: &mut EvalContext<'_>,
        cancel: &Cancel,
    ) -> Result<Evaluation, CallFailure> {
        self.evaluate_clause(clause, input, limits, ctx, cancel)
            .map(|clause| clause.evaluation)
    }

    /// Evaluate the checked clause over already admitted observations and
    /// retain its complete native result, including the reports, trail and
    /// receiver path. A backend must return its typed unsupported cause when
    /// it cannot produce the complete result for the selected clause.
    ///
    /// # Errors
    /// The original typed clause failure, cancellation or unsupported entry.
    fn evaluate_clause(
        &self,
        clause: &QualifiedName,
        input: &AdmittedObservations,
        limits: &CallLimits,
        ctx: &mut EvalContext<'_>,
        cancel: &Cancel,
    ) -> Result<ClauseEvaluation, CallFailure>;

    /// Evaluate a checked expression over its parameter values and object
    /// environment, over the caller's existing `ctx` and bounded by
    /// `limits.session`. Backends that prepare the selected expression during
    /// `prepare` can retain it by its [`EntrySelection::Expression`] root.
    /// Every backend implements this route explicitly; one that cannot run
    /// expressions returns [`CallFailure::Unsupported`] with its own identity.
    fn evaluate_expression(
        &self,
        expression: &ExpressionRecord,
        arguments: &[Value],
        environment: &ObjectEnvironment,
        limits: &CallLimits,
        ctx: &mut EvalContext<'_>,
        cancel: &Cancel,
    ) -> Result<Evaluation, CallFailure>;
}

/// An execution backend (ADR-029 EB-1).
pub trait ExecutionBackend {
    /// The stable implementation kind, checked before a supplied slot is dispatched.
    fn backend_kind(&self) -> ExecutionBackendChoice;

    /// What this backend prepared; it may borrow the package.
    type Prepared<'p>: PreparedEntries + 'p;

    /// Prepare `entries` of `package`. An entry this backend cannot run is
    /// recorded in the prepared value as unsupported and does not fail the
    /// `prepare`.
    ///
    /// # Errors
    /// [`PrepareFailure`] when a prepare limit is reached, the handle is
    /// cancelled, or a backend invariant breaks.
    fn prepare<'p>(
        &self,
        package: &'p CheckedPackage,
        entries: &[EntrySelection],
        limits: &PrepareLimits,
        cancel: &Cancel,
    ) -> Result<Self::Prepared<'p>, PrepareFailure>;
}

/// The object-safe form of [`ExecutionBackend`] (FR-296), implemented for
/// every backend by boxing its prepared value.
pub trait SuppliedBackend {
    /// The kind declared by the supplied execution implementation.
    fn backend_kind(&self) -> ExecutionBackendChoice;

    /// [`ExecutionBackend::prepare`], boxed.
    ///
    /// # Errors
    /// As [`ExecutionBackend::prepare`].
    fn prepare_entries<'p>(
        &self,
        package: &'p CheckedPackage,
        entries: &[EntrySelection],
        limits: &PrepareLimits,
        cancel: &Cancel,
    ) -> Result<Box<dyn PreparedEntries + 'p>, PrepareFailure>;
}

impl<B: ExecutionBackend> SuppliedBackend for B {
    #[implements("FR-296-AC-6", "FR-279-AC-7")]
    fn backend_kind(&self) -> ExecutionBackendChoice {
        ExecutionBackend::backend_kind(self)
    }

    fn prepare_entries<'p>(
        &self,
        package: &'p CheckedPackage,
        entries: &[EntrySelection],
        limits: &PrepareLimits,
        cancel: &Cancel,
    ) -> Result<Box<dyn PreparedEntries + 'p>, PrepareFailure> {
        let prepared = self.prepare(package, entries, limits, cancel)?;
        Ok(Box::new(prepared))
    }
}

/// The backends the caller supplies. The interpreter is always available, so
/// it has no member; `default()` supplies the interpreter alone.
#[derive(Clone, Copy, Default)]
pub struct SuppliedBackends<'a> {
    /// The ahead-of-time backend, if linked.
    pub aot: Option<&'a dyn SuppliedBackend>,
    /// The just-in-time backend, if linked.
    pub jit: Option<&'a dyn SuppliedBackend>,
}

impl<'a> SuppliedBackends<'a> {
    /// The supplied backend `choice` names, `None` for the interpreter,
    /// which `fsl-eval` owns (FR-296).
    ///
    /// # Errors
    /// [`UnsupportedEntry`] with cause `NotSupplied` when `choice` is a
    /// backend the caller did not supply under its declared kind.
    #[implements("FR-296-AC-2", "FR-296-AC-6")]
    pub fn member(
        &self,
        choice: ExecutionBackendChoice,
    ) -> Result<Option<&'a dyn SuppliedBackend>, UnsupportedEntry> {
        let member = match choice {
            ExecutionBackendChoice::Interpreter => return Ok(None),
            ExecutionBackendChoice::Aot => self.aot,
            ExecutionBackendChoice::Jit => self.jit,
        };
        member
            .filter(|implementation| implementation.backend_kind() == choice)
            .map(Some)
            .ok_or(UnsupportedEntry {
                backend: choice,
                cause: UnsupportedCause::NotSupplied,
            })
    }
}

/// The compile visits and code bytes of one `prepare` (FR-294). A backend
/// admits each checked node before translating it and the byte length of each
/// block before retaining it. Both admissions poll cancellation.
#[derive(Debug)]
pub struct PrepareSteps<'a> {
    limits: &'a PrepareLimits,
    cancel: &'a Cancel,
    nodes: u64,
    bytes: u64,
}

impl<'a> PrepareSteps<'a> {
    /// A preparation with no visits or retained code bytes yet.
    #[must_use]
    pub const fn new(limits: &'a PrepareLimits, cancel: &'a Cancel) -> Self {
        Self {
            limits,
            cancel,
            nodes: 0,
            bytes: 0,
        }
    }

    /// Admit one checked node for translation.
    ///
    /// # Errors
    /// [`PrepareFailure::Cancelled`] for a cancelled handle, else
    /// [`PrepareFailure::Limit`] naming the compile step bound.
    pub fn visit_node(&mut self) -> Result<(), PrepareFailure> {
        self.poll()?;
        let reached = u128::from(self.nodes) + 1;
        if reached > u128::from(self.limits.compile_steps) {
            return Err(PrepareFailure::Limit(LimitExceeded::new(
                Setting::PrepareCompileSteps,
                self.limits.compile_steps,
                reached,
            )));
        }
        self.nodes += 1;
        Ok(())
    }

    /// Admit a generated code block of `length` bytes.
    ///
    /// # Errors
    /// As [`Self::visit_node`], for `prepare.code_bytes`.
    pub fn visit_block(&mut self, length: u64) -> Result<(), PrepareFailure> {
        self.poll()?;
        let reached = u128::from(self.bytes) + u128::from(length);
        if reached > u128::from(self.limits.code_bytes) {
            return Err(PrepareFailure::Limit(LimitExceeded::new(
                Setting::PrepareCodeBytes,
                self.limits.code_bytes,
                reached,
            )));
        }
        self.bytes += length;
        Ok(())
    }

    /// Generated code bytes admitted so far during this preparation.
    #[implements("FR-294-AC-6")]
    #[must_use]
    pub const fn code_bytes(&self) -> u64 {
        self.bytes
    }

    fn poll(&self) -> Result<(), PrepareFailure> {
        self.cancel
            .cause()
            .map_or(Ok(()), |cause| Err(PrepareFailure::Cancelled(cause)))
    }
}

/// The interpreter backend: it accepts every entry S6a accepts, translates
/// nothing, and runs S6a.
#[derive(Clone, Copy, Debug, Default)]
pub struct Interpreter;

/// What [`Interpreter`] prepared: the package, nothing translated.
#[derive(Debug)]
pub struct InterpreterPrepared<'p> {
    package: &'p CheckedPackage,
}

impl ExecutionBackend for Interpreter {
    #[implements("FR-296-AC-6", "FR-279-AC-7")]
    fn backend_kind(&self) -> filament_eval::ExecutionBackendChoice {
        filament_eval::ExecutionBackendChoice::Interpreter
    }

    type Prepared<'p> = InterpreterPrepared<'p>;

    fn prepare<'p>(
        &self,
        package: &'p CheckedPackage,
        _entries: &[EntrySelection],
        _limits: &PrepareLimits,
        cancel: &Cancel,
    ) -> Result<InterpreterPrepared<'p>, PrepareFailure> {
        match cancel.cause() {
            Some(cause) => Err(PrepareFailure::Cancelled(cause)),
            None => Ok(InterpreterPrepared { package }),
        }
    }
}

impl PreparedEntries for InterpreterPrepared<'_> {
    fn unsupported(&self) -> &[(EntrySelection, UnsupportedEntry)] {
        &[]
    }

    fn call(&self, request: PreparedCall<'_, '_>) -> Result<Evaluation, CallFailure> {
        let PreparedCall {
            entry: function,
            arguments,
            environment,
            limits,
            ctx,
            run,
            cancel,
        } = request;
        if let Some(cause) = cancel.cause() {
            return Err(CallFailure::Cancelled(cause));
        }
        let evaluation = crate::value::call_checked_package_with_session_limits(
            self.package,
            function,
            copy_arguments(arguments, ctx)?,
            environment,
            ctx,
            run,
            limits.session,
        );
        if let Some(cause) = cancel.tripped() {
            return Err(CallFailure::Cancelled(cause));
        }
        evaluation
    }

    #[implements("FR-294-AC-1")]
    fn evaluate_clause(
        &self,
        clause: &QualifiedName,
        input: &AdmittedObservations,
        limits: &CallLimits,
        ctx: &mut EvalContext<'_>,
        cancel: &Cancel,
    ) -> Result<ClauseEvaluation, CallFailure> {
        if let Some(cause) = cancel.cause() {
            return Err(CallFailure::Cancelled(cause));
        }
        let evaluation = crate::value::evaluate_clause_with_session_limits(
            self.package,
            clause,
            input,
            limits.session,
            ctx,
        );
        if let Some(cause) = cancel.tripped() {
            return Err(CallFailure::Cancelled(cause));
        }
        evaluation
    }

    #[implements("FR-279-AC-6", "FR-403-AC-13")]
    fn evaluate_expression(
        &self,
        expression: &ExpressionRecord,
        arguments: &[Value],
        environment: &ObjectEnvironment,
        limits: &CallLimits,
        ctx: &mut EvalContext<'_>,
        cancel: &Cancel,
    ) -> Result<Evaluation, CallFailure> {
        if let Some(cause) = cancel.cause() {
            return Err(CallFailure::Cancelled(cause));
        }
        let evaluation = self
            .package
            .evaluate_execute_expression_with_session_limits(
                expression,
                copy_arguments(arguments, ctx)?,
                environment,
                limits.session,
                ctx,
            );
        if let Some(cause) = cancel.tripped() {
            return Err(CallFailure::Cancelled(cause));
        }
        evaluation
    }
}

impl InterpreterPrepared<'_> {
    /// Evaluate the named checked clause and retain its complete native report.
    ///
    /// # Errors
    /// Returns the clause evaluation's original failure or cancellation.
    pub fn evaluate_clause(
        &self,
        clause: &QualifiedName,
        input: &AdmittedObservations,
        limits: &CallLimits,
        ctx: &mut EvalContext<'_>,
        cancel: &Cancel,
    ) -> Result<ClauseEvaluation, CallFailure> {
        PreparedEntries::evaluate_clause(self, clause, input, limits, ctx, cancel)
    }
}

/// A copy of each call argument under the context's bounds and storage; a
/// stop names the argument it stopped on.
fn copy_arguments(arguments: &[Value], ctx: &EvalContext<'_>) -> Result<Vec<Value>, CallFailure> {
    let mut copied = Vec::new();
    copied.try_reserve_exact(arguments.len()).map_err(|_| CallFailure::Storage {
        parameter: 0,
        stop: Stop::Physical(filament_exact::PhysicalStop::Allocation {
            requested_bytes: arguments.len().saturating_mul(std::mem::size_of::<Value>()),
        }),
    })?;
    for (parameter, argument) in arguments.iter().enumerate() {
        copied.push(
            argument
                .checked_copy(ctx.bounds(), ctx.builder())
                .map_err(|stop| CallFailure::Storage { parameter, stop })?,
        );
    }
    Ok(copied)
}

/// What `execute` calls.
#[derive(Debug)]
#[allow(
    clippy::large_enum_variant,
    reason = "FR-279 states the clause input by value"
)]
pub enum ExecuteSelection {
    /// A function, its argument values in parameter order and the objects it
    /// reads.
    Function {
        /// The function.
        name: QualifiedName,
        /// Its arguments.
        arguments: Vec<Value>,
        /// The object environment the call reads objects from.
        environment: ObjectEnvironment,
    },
    /// A state clause and the observations FR-106 admitted for it, which
    /// supply every object and value it reads.
    Clause {
        /// The clause.
        clause: QualifiedName,
        /// The admitted observations.
        input: AdmittedObservations,
    },
    /// A checked expression and the values and objects it reads.
    Expression {
        /// The checked expression, retained by a shared handle.
        expression: Arc<ExpressionRecord>,
        /// Parameter values in the order the expression declares them.
        arguments: Vec<Value>,
        /// The object environment the expression reads.
        environment: ObjectEnvironment,
    },
}

/// FR-279: the `execute` request.
#[derive(Debug)]
pub struct ExecuteRequest {
    /// The entry to run.
    pub selection: ExecuteSelection,
    /// The backend that runs it (FR-296); `Interpreter` by default.
    pub backend: ExecutionBackendChoice,
}

/// FR-279: preparation and session limits `execute` runs under. The caller
/// supplies the route's `&mut EvalContext` separately.
#[derive(Clone, Copy, Debug)]
pub struct ExecuteLimits {
    /// The one `PrepareLimits` that applies to whichever backend is chosen.
    pub prepare: PrepareLimits,
    /// The evaluator session's live-occurrence bound (NFR-130).
    pub session: SessionLimits,
}

/// One execution's actual backend and evaluation, independent of the outcome
/// document's backend-neutral encoding (FR-279-AC-7).
#[derive(Debug)]
pub struct Executed {
    /// The successfully selected backend that ran this evaluation.
    pub backend: ExecutionBackendChoice,
    /// The backend's evaluation, unchanged by selection.
    pub evaluation: Evaluation,
}

/// FR-279: run a checked function or clause through the chosen backend:
/// prepare exactly the selected entry under `limits.prepare`, then call or
/// evaluate it.
///
/// # Errors
/// [`CallFailure::Unsupported`] when the chosen backend is not supplied or
/// listed the entry unsupported; [`CallFailure::Limit`] when `prepare`
/// reached a prepare limit; [`CallFailure::Cancelled`] or
/// [`CallFailure::Fault`] from `prepare` or the run; otherwise the run's.
#[implements("FR-279-AC-6", "FR-279-AC-7", "FR-296-AC-6", "FR-403-AC-13")]
pub fn execute(
    package: &CheckedPackage,
    request: &ExecuteRequest,
    backends: &SuppliedBackends<'_>,
    limits: &ExecuteLimits,
    ctx: &mut EvalContext<'_>,
    run: &mut SuppliedRun,
    cancel: &Cancel,
) -> Result<Executed, CallFailure> {
    let entry = match &request.selection {
        ExecuteSelection::Function { name, .. } => EntrySelection::function(name.clone()),
        ExecuteSelection::Clause { clause, .. } => EntrySelection::clause(clause.clone()),
        ExecuteSelection::Expression { expression, .. } => EntrySelection::expression(
            package
                .checked()
                .node_key(expression.term().body().root())
                .cloned(),
        ),
    };
    let interpreter = Interpreter;
    let chosen: &dyn SuppliedBackend = backends
        .member(request.backend)
        .map_err(CallFailure::Unsupported)?
        .unwrap_or(&interpreter);
    let backend = chosen.backend_kind();
    let prepared = chosen
        .prepare_entries(
            package,
            std::slice::from_ref(&entry),
            &limits.prepare,
            cancel,
        )
        .map_err(call_failure)?;
    if let Some((_, unsupported)) = prepared
        .unsupported()
        .iter()
        .find(|(listed, _)| *listed == entry)
    {
        let unsupported = unsupported
            .checked_copy(ctx.bounds(), ctx.builder())
            .map_err(|stop| call_failure(PrepareFailure::Stopped(stop)))?;
        return Err(CallFailure::Unsupported(unsupported));
    }
    let evaluation = match &request.selection {
        ExecuteSelection::Function {
            name,
            arguments,
            environment,
        } => prepared.call(PreparedCall {
            entry: name,
            arguments,
            environment,
            limits: &CallLimits {
                session: limits.session,
            },
            ctx,
            run,
            cancel,
        }),
        ExecuteSelection::Clause { clause, input } => prepared.evaluate(
            clause,
            input,
            &CallLimits {
                session: limits.session,
            },
            ctx,
            cancel,
        ),
        ExecuteSelection::Expression {
            expression,
            arguments,
            environment,
        } => prepared.evaluate_expression(
            expression,
            arguments,
            environment,
            &CallLimits {
                session: limits.session,
            },
            ctx,
            cancel,
        ),
    }?;
    Ok(Executed {
        backend,
        evaluation,
    })
}

/// FR-279: a `prepare` failure as the call failure `execute` returns. A
/// reached limit becomes the leaf's locus-free [`PrepareLimitReached`]; a
/// limit naming a setting that is not a prepare setting, or a counter beyond
/// `u64`, is a backend invariant break.
fn call_failure(failure: PrepareFailure) -> CallFailure {
    match failure {
        PrepareFailure::Limit(limit) => {
            let setting = match limit.setting() {
                Setting::PrepareCompileSteps => PrepareSetting::CompileWorkUnits,
                Setting::PrepareCodeBytes => PrepareSetting::CodeBytes,
                _ => {
                    return CallFailure::Fault(InternalFault::new(
                        "execution",
                        "a-prepare-limit-names-a-prepare-setting",
                    ))
                }
            };
            match u64::try_from(limit.actual()) {
                Ok(actual) => CallFailure::Limit(PrepareLimitReached {
                    setting,
                    bound: limit.configured_bound(),
                    actual,
                }),
                Err(_) => CallFailure::Fault(InternalFault::new(
                    "execution",
                    "a-prepare-counter-fits-u64",
                )),
            }
        }
        PrepareFailure::Cancelled(cause) => CallFailure::Cancelled(cause),
        PrepareFailure::Fault(fault) => CallFailure::Fault(fault),
        // A preparation stop belongs to no parameter.
        PrepareFailure::Stopped(stop) => CallFailure::Storage { parameter: 0, stop },
    }
}
