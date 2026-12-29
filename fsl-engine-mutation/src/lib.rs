// SPDX-License-Identifier: AGPL-3.0-or-later
//! Ordered proposals from bounded calls to checked FSL Boolean functions.
//!
//! A backend result is a proposal. The analyzer owns independent checking
//! and replay before a proposal can enter an assessment.
#![forbid(unsafe_code)]

use filament_eval::{CallFailure, FamilyOutcome, StorageLimits};
use filament_exact::{
    Bounds, Integer, NodeKey, Outcome, SemanticStop, Stop, StorageBudget, StorageClass,
    StorageLease, Undefined, Value, ValueType,
};
use filament_semantic_value::location::ExpressionLocation;
use filament_semantic_value::supplied_stop::{SuppliedLimits, SuppliedRun};
use fsl_eval::context::{EvalContext, StorageSettings};
use fsl_eval::execution::{
    CallLimits, EntrySelection, ExecutionBackend, PrepareFailure, PrepareLimits, PreparedCall,
    PreparedEntries,
};
use fsl_foundation::QualifiedName;
pub use fsl_foundation::campaign_workers::{WORKER_STACK_BYTES, WorkerTeam};
use fsl_package::CheckedPackage;
use fsl_semantics::model::object_environment::ObjectEnvironment;
use ix_trace_rs::implements;
use std::sync::atomic::{AtomicUsize, Ordering};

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

/// Why an optional exact domain column could not be prepared.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum DomainColumnDecline {
    /// The domain does not have a representable nonempty row count.
    Domain,
    /// Caller-owned isolated storage refused the exact column reservation.
    Storage,
    /// The column allocation failed after the caller's reservation.
    Allocation,
    /// Cancellation arrived while the optional column was being filled.
    Cancelled,
}

/// Immutable exact integer inputs for one campaign domain.
pub struct PreparedDomainColumn {
    domain: Domain,
    inputs: Vec<i64>,
    reserved_bytes: u64,
    column_call_rows: AtomicUsize,
    fallback_call_rows: AtomicUsize,
    _storage: StorageLease,
}

impl PreparedDomainColumn {
    /// Prepare one exact integer input per ordinal under isolated storage.
    pub fn prepare(
        domain: Domain,
        storage: &StorageBudget,
        cancel: &filament_exact::Cancel,
    ) -> Result<Self, DomainColumnDecline> {
        if cancel.cause().is_some() {
            return Err(DomainColumnDecline::Cancelled);
        }
        let count = domain.rows().ok_or(DomainColumnDecline::Domain)?;
        let row_bytes = count
            .checked_mul(core::mem::size_of::<i64>())
            .ok_or(DomainColumnDecline::Allocation)?;
        let column_owner_bytes = core::mem::size_of::<Self>()
            .checked_add(2 * core::mem::size_of::<usize>())
            .and_then(|bytes| bytes.checked_add(core::mem::align_of::<Self>()))
            .ok_or(DomainColumnDecline::Allocation)?;
        let reserved_bytes = row_bytes
            .checked_add(column_owner_bytes)
            .and_then(|bytes| u64::try_from(bytes).ok())
            .ok_or(DomainColumnDecline::Allocation)?;
        let lease = storage
            .reserve(reserved_bytes)
            .map_err(|_| DomainColumnDecline::Storage)?;
        if cancel.cause().is_some() {
            return Err(DomainColumnDecline::Cancelled);
        }
        let mut inputs = Vec::new();
        inputs
            .try_reserve_exact(count)
            .map_err(|_| DomainColumnDecline::Allocation)?;
        for ordinal in 0..count {
            if cancel.cause().is_some() {
                return Err(DomainColumnDecline::Cancelled);
            }
            let input = domain.input(ordinal).ok_or(DomainColumnDecline::Domain)?;
            inputs.push(input);
        }
        Ok(Self {
            domain,
            inputs,
            reserved_bytes,
            column_call_rows: AtomicUsize::new(0),
            fallback_call_rows: AtomicUsize::new(0),
            _storage: lease,
        })
    }

    /// Check that the whole requested slice belongs to this exact domain.
    pub fn covers(&self, domain: Domain, start: usize, end: usize) -> bool {
        domain == self.domain
            && domain.rows() == Some(self.inputs.len())
            && start <= end
            && end <= self.inputs.len()
    }

    /// Return the exact input for this domain and ordinal.
    pub fn input(&self, domain: Domain, ordinal: usize) -> Option<i64> {
        if domain != self.domain {
            return None;
        }
        self.inputs.get(ordinal).copied()
    }

    /// Number of exact integer inputs in the column.
    pub fn len(&self) -> usize {
        self.inputs.len()
    }

    /// Whether this column has no values.
    pub fn is_empty(&self) -> bool {
        self.inputs.is_empty()
    }

    /// Caller-owned reservation held while this column lives.
    pub fn reserved_bytes(&self) -> u64 {
        self.reserved_bytes
    }

    /// Record a call routed through the prepared column or ordinary path.
    pub fn record_call(&self, used_column: bool) {
        let counter = if used_column {
            &self.column_call_rows
        } else {
            &self.fallback_call_rows
        };
        counter.fetch_add(1, Ordering::Relaxed);
    }

    /// Actual call rows selected through each path.
    pub fn call_rows(&self) -> (usize, usize) {
        (
            self.column_call_rows.load(Ordering::Relaxed),
            self.fallback_call_rows.load(Ordering::Relaxed),
        )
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
        let argument = Value::Integer(Integer::from(input));
        self.call_argument(prepared, predicate, &argument, bounds)
    }

    /// Run one exact checked call from an integer supplied by a prepared domain column.
    ///
    /// This uses the same prepared entry, evaluator context, supplied-value
    /// admission and limits as [`Self::call`].
    #[implements("FR-1075-AC-1", "FR-1075-AC-2")]
    pub fn call_integer(
        self,
        prepared: &dyn PreparedEntries,
        predicate: Predicate<'_>,
        input: i64,
        bounds: &Bounds,
    ) -> Cell {
        let argument = Value::Integer(Integer::from(input));
        self.call_argument(prepared, predicate, &argument, bounds)
    }

    fn call_argument(
        self,
        prepared: &dyn PreparedEntries,
        predicate: Predicate<'_>,
        input: &Value,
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
                arguments: core::slice::from_ref(input),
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

    /// Evaluate one prepared integer input under the same call context and
    /// per-invocation limits as [`Self::row`].
    pub fn integer(&self, input: i64) -> Cell {
        self.budget
            .call_integer(self.prepared, self.predicate, input, self.bounds)
    }
}

#[cfg(test)]
mod tests {
    use filament_exact::{Cancel, CancelCause, StorageBudget, StorageClass};
    use ix_trace_rs::trace;

    use super::{Domain, DomainColumnDecline, PreparedDomainColumn};

    #[test]
    #[trace("FR-1075-AC-1")]
    fn prepared_domain_column_preserves_exact_domain_and_ordinal_identity() {
        let domain = Domain { first: -1, last: 1 };
        let workspace = StorageBudget::new(StorageClass::Retained, 4096);
        let column = PreparedDomainColumn::prepare(domain, &workspace, &Cancel::new()).unwrap();

        assert_eq!(column.len(), 3);
        assert_eq!(column.input(domain, 1), Some(0));
        assert_eq!(column.input(Domain { first: 0, last: 2 }, 1), None);
        assert_eq!(column.input(domain, 3), None);
        assert!(column.covers(domain, 0, 3));
        assert!(!column.covers(domain, 0, 4));
        assert!(!column.covers(Domain { first: 0, last: 2 }, 0, 3));
        assert_eq!(workspace.live(), column.reserved_bytes());

        drop(column);
        assert_eq!(workspace.live(), 0);

        let cancelled = Cancel::new();
        cancelled.cancel(CancelCause::Requested);
        assert!(matches!(
            PreparedDomainColumn::prepare(domain, &workspace, &cancelled),
            Err(DomainColumnDecline::Cancelled)
        ));
        assert_eq!(workspace.live(), 0);
    }
}
