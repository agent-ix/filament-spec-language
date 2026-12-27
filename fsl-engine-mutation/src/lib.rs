// SPDX-License-Identifier: AGPL-3.0-or-later
//! Ordered proposals from bounded calls to checked FSL Boolean functions.
//!
//! A backend result is a proposal. The analyzer owns independent checking
//! and replay before a proposal can enter an assessment.
#![forbid(unsafe_code)]

use filament_eval::{CallFailure, FamilyOutcome, StorageLimits};
use filament_exact::{
    Bounds, Integer, NodeKey, Outcome, SemanticStop, Stop, StorageBudget, StorageClass, Undefined,
    Value, ValueType,
};
use filament_semantic_value::location::ExpressionLocation;
use filament_semantic_value::supplied_stop::{SuppliedLimits, SuppliedRun};
use fsl_eval::context::{EvalContext, StorageSettings};
use fsl_eval::execution::{
    CallLimits, EntrySelection, ExecutionBackend, PrepareFailure, PrepareLimits, PreparedCall,
    PreparedEntries,
};
use fsl_foundation::QualifiedName;
use fsl_package::CheckedPackage;
use fsl_semantics::model::object_environment::ObjectEnvironment;
use ix_trace_rs::implements;
use rayon::prelude::*;

/// One exact inclusive integer domain.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct Domain {
    /// First value, included.
    pub first: i64,
    /// Last value, included.
    pub last: i64,
}

impl Domain {
    /// Number of inputs if the range is nonempty and fits a native index.
    pub fn rows(self) -> Option<usize> {
        usize::try_from(i128::from(self.last) - i128::from(self.first) + 1)
            .ok()
            .filter(|rows| *rows != 0)
    }

    /// The canonical input at an ordinal in this domain.
    pub fn input(self, ordinal: usize) -> Option<i64> {
        let input = i64::try_from(i128::from(self.first) + i128::try_from(ordinal).ok()?).ok()?;
        (input <= self.last).then_some(input)
    }
}

/// The authored package and named checked predicate selected for evaluation.
#[derive(Clone, Copy)]
pub struct Predicate<'p> {
    /// Source-admitted and checked package.
    pub package: &'p CheckedPackage,
    /// Unqualified name of a function in this package.
    pub entry: &'p QualifiedName,
}

impl<'p> Predicate<'p> {
    /// Resolve the admitted checked identity and verify the exact domain.
    ///
    /// Only unary Boolean functions over the matching declared integer
    /// interval enter this campaign.
    #[implements("FR-1075-AC-1", "FR-1075-AC-2")]
    pub fn admit(self, domain: Domain) -> Option<&'p NodeKey> {
        let [name] = self.entry.segments() else {
            return None;
        };
        let function = self.package.checked().functions().callable(name.as_str())?;
        let [(_, ValueType::Int(interval))] = function.parameters() else {
            return None;
        };
        (matches!(function.result(), ValueType::Boolean)
            && interval.lower() == &Integer::from(domain.first)
            && interval.upper() == &Integer::from(domain.last))
            .then(|| function.identity())
    }

    /// Prepare this exact package and entry under one admitted allowance.
    pub fn prepare<B: ExecutionBackend>(
        self,
        backend: &B,
        limits: &PrepareLimits,
        bounds: &Bounds,
    ) -> Result<B::Prepared<'p>, PrepareFailure> {
        backend.prepare(
            self.package,
            &[EntrySelection::function(self.entry.clone())],
            limits,
            bounds.cancel(),
        )
    }
}

/// A defined Boolean or a located mathematical undefined outcome.
#[derive(Debug, Eq, PartialEq)]
pub enum ValueObservation {
    /// The predicate completed.
    Boolean(bool),
    /// A native mathematical undefined operation.
    Undefined {
        /// Evaluator cause.
        cause: Undefined,
        /// Exact occurrence of the undefined operation.
        location: ExpressionLocation,
    },
}

/// Why a cell cannot contribute an observation.
#[derive(Debug, Eq, PartialEq)]
pub enum CellStop {
    /// A supplied call failed before yielding an evaluation.
    Call(Box<CallFailure>),
    /// The native value evaluator stopped.
    Evaluation(Stop),
    /// An outcome has no supported Boolean or undefined representation.
    UnsupportedOutcome,
}

/// One attempted call result.
pub type Cell = Result<ValueObservation, CellStop>;

/// Per-call ceilings whose footprints are reserved by the campaign.
#[derive(Clone, Copy, Debug)]
pub struct CallBudget {
    /// Evaluator frame and occurrence allowance.
    pub call: CallLimits,
    /// Per-invocation supplied admission counters.
    pub supplied: SuppliedLimits,
    /// Per-invocation evaluator builder and pending storage.
    pub storage: StorageLimits,
    /// Per-invocation supplied admission storage.
    pub admission_bytes: u64,
}

impl CallBudget {
    /// Total logical reservation for one live call.
    pub fn bytes(self) -> Option<u64> {
        self.storage
            .builder_bytes
            .checked_add(self.storage.pending_bytes)?
            .checked_add(self.admission_bytes)
    }

    /// Run one exact checked call within an independently owned invocation.
    #[implements("FR-1075-AC-1", "FR-1075-AC-2")]
    pub fn call(
        self,
        prepared: &dyn PreparedEntries,
        predicate: Predicate<'_>,
        input: i64,
        bounds: &Bounds,
    ) -> Cell {
        let settings = StorageSettings {
            builder: "storage.builder_bytes",
            pending: "storage.session_bytes",
        };
        let mut ctx = EvalContext::route_root(bounds, self.storage, settings);
        let environment = ObjectEnvironment::default();
        let mut run = SuppliedRun::new(
            self.supplied,
            bounds.clone(),
            StorageBudget::new(StorageClass::Builder, self.admission_bytes),
        )
        .map_err(|stop| CellStop::Call(Box::new(CallFailure::Supplied(stop))))?;
        let evaluation = prepared
            .call(PreparedCall {
                entry: predicate.entry,
                arguments: &[Value::Integer(Integer::from(input))],
                environment: &environment,
                limits: &self.call,
                ctx: &mut ctx,
                run: &mut run,
                cancel: bounds.cancel(),
            })
            .map_err(|failure| CellStop::Call(Box::new(failure)))?;
        match evaluation.outcome {
            FamilyOutcome::Evaluated(Outcome::Completed(Value::Boolean(value))) => {
                Ok(ValueObservation::Boolean(value))
            }
            FamilyOutcome::Evaluated(Outcome::Stopped(Stop::Semantic(
                SemanticStop::Undefined(cause),
            ))) => {
                let location = evaluation.location.ok_or(CellStop::UnsupportedOutcome)?;
                Ok(ValueObservation::Undefined { cause, location })
            }
            FamilyOutcome::Evaluated(Outcome::Stopped(stop)) => Err(CellStop::Evaluation(stop)),
            _ => Err(CellStop::UnsupportedOutcome),
        }
    }
}

/// Configured stack per campaign worker, accounted for by the caller.
pub const WORKER_STACK_BYTES: usize = 1024 * 1024;

/// A campaign-owned pool. Helpers write each result in its admitted slot.
pub struct WorkerTeam(Option<rayon::ThreadPool>);

impl WorkerTeam {
    /// Start the workers once. One worker runs inline.
    pub fn new(workers: usize) -> Result<Self, rayon::ThreadPoolBuildError> {
        if workers <= 1 {
            return Ok(Self(None));
        }
        rayon::ThreadPoolBuilder::new()
            .num_threads(workers)
            .stack_size(WORKER_STACK_BYTES)
            .build()
            .map(|pool| Self(Some(pool)))
    }

    /// Fill an already reserved window in canonical storage order.
    pub fn fill<T: Send>(&self, window: &mut [T], evaluate: impl Fn(usize) -> T + Send + Sync) {
        if let Some(pool) = &self.0 {
            pool.install(|| {
                window.par_iter_mut().enumerate().for_each(|(index, slot)| {
                    *slot = evaluate(index);
                });
            });
        } else {
            for (index, slot) in window.iter_mut().enumerate() {
                *slot = evaluate(index);
            }
        }
    }
}

/// Same operation context for all calls of a prepared predicate.
pub struct Calls<'a, 'p, P> {
    /// Predicate that owns the prepared entry.
    pub predicate: Predicate<'p>,
    /// Entry prepared for this package.
    pub prepared: &'a P,
    /// Per-call storage and evaluator limits.
    pub budget: CallBudget,
    /// Exact value limits and shared campaign cancellation.
    pub bounds: &'a Bounds,
}

impl<P: PreparedEntries> Calls<'_, '_, P> {
    /// Evaluate a row under the already admitted domain and per-call limits.
    pub fn row(&self, domain: Domain, ordinal: usize) -> Cell {
        let input = domain.input(ordinal).ok_or(CellStop::UnsupportedOutcome)?;
        self.budget
            .call(self.prepared, self.predicate, input, self.bounds)
    }
}
