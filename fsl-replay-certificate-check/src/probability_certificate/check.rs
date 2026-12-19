// SPDX-License-Identifier: AGPL-3.0-or-later
//! The counting context of one probability certificate check (FR-203).
//!
//! Every state and edge visit of a check counts against the one item-wide
//! `exact_prob.max_state_edge_visits` bound, checked before the visit. A check
//! that starts its own [`ProbabilityCheck`] counts from zero; a check run inside
//! an item borrows the item's, so production, checking, witness replay and
//! re-exploration never reset it. A reached bound, a deadline or a cancellation
//! is a stop, never a verdict. Exact arithmetic polls the cancellation inside
//! each operation and enforces the document's scalar-bit ceiling.

use filament_exact::{
    Bounds, Cancel, Outcome, Rational, RationalArithmetic, StorageBudget, StorageClass, ValueLimits,
};
use fsl_foundation::exec::{Exec, StorageOwner};

use super::ProbabilityDocumentError;
use super::ProbabilityDocumentLimits;

/// The item-wide state and edge visit setting (FR-203).
pub const MAX_STATE_EDGE_VISITS: &str = "exact_prob.max_state_edge_visits";
/// The setting a byte stop of a checker pass names.
const STORAGE_SETTING: &str = "exact_prob.storage_bytes";

/// The bounds a probability check runs under: the document ceilings, the scalar
/// size cap as the kernel's integer-bit limit, the working storage and the
/// caller's cancellation handle.
#[derive(Clone, Debug)]
pub struct ProbabilityBounds {
    visits: u64,
    bounds: Bounds,
    storage: StorageBudget,
}

impl ProbabilityBounds {
    /// Bound a check by `limits` and the caller's `cancel` handle.
    #[must_use]
    pub fn new(limits: &ProbabilityDocumentLimits, cancel: &Cancel) -> Self {
        let value = ValueLimits {
            integer_bits: limits.scalar_bits,
            decimal_digits: u64::MAX,
            scale_expansion: u64::MAX,
            text_input_bytes: u64::MAX,
            text_scalars: u64::MAX,
            normalized_scalars: u64::MAX,
            unit_edges: u64::MAX,
            value_occurrences: u64::MAX,
        };
        Self {
            visits: limits.state_edge_visits,
            bounds: Bounds::new(value, cancel.clone()),
            storage: StorageBudget::new(StorageClass::Workspace, limits.storage_bytes),
        }
    }
}

/// The counts of one probability item or standalone check.
pub struct ProbabilityCheck<'a> {
    exec: Exec<'a>,
    bounds: &'a ProbabilityBounds,
}

impl<'a> ProbabilityCheck<'a> {
    /// Start counting from zero under `bounds`.
    #[must_use]
    pub fn start(bounds: &'a ProbabilityBounds) -> Self {
        let owner = StorageOwner::new(bounds.storage.clone(), STORAGE_SETTING);
        Self {
            exec: Exec::route_root(&bounds.bounds, owner),
            bounds,
        }
    }

    /// Poll the caller's cancellation and deadline.
    ///
    /// # Errors
    ///
    /// [`ProbabilityDocumentError::Stopped`] with a `cancelled` or `deadline` record.
    pub fn poll(&self) -> Result<(), ProbabilityDocumentError> {
        self.exec.poll().map_err(ProbabilityDocumentError::Stopped)
    }

    /// One state or edge visit, checked before it is taken.
    ///
    /// # Errors
    ///
    /// A `search-limit` stop naming `exact_prob.max_state_edge_visits`, the
    /// bound and the needed count, or a cancel or deadline stop.
    pub fn visit(&self) -> Result<(), ProbabilityDocumentError> {
        self.poll()?;
        self.exec
            .visit(MAX_STATE_EDGE_VISITS, self.bounds.visits)
            .map_err(ProbabilityDocumentError::Stopped)
    }

    /// `edges` consecutive visits, each checked before it is taken.
    ///
    /// # Errors
    ///
    /// As [`Self::visit`].
    pub fn visit_edges(&self, edges: usize) -> Result<(), ProbabilityDocumentError> {
        for _ in 0..edges {
            self.visit()?;
        }
        Ok(())
    }

    /// Exact rational arithmetic that polls inside the operation and refuses a
    /// result over the scalar-bit ceiling.
    pub fn arithmetic(&self, operation: RationalArithmetic<'_>) -> Outcome<Rational> {
        filament_exact::evaluate_rational_arithmetic(
            operation,
            None,
            &self.bounds.bounds,
            &self.bounds.storage,
        )
    }

    /// Order two exact numbers under the same bounds.
    pub fn order(
        &self,
        operator: filament_exact::OrderingOperator,
        operands: filament_exact::OrderedOperands<'_>,
    ) -> Outcome<bool> {
        filament_exact::order_numbers(
            operator,
            operands,
            &self.bounds.bounds,
            &self.bounds.storage,
        )
    }

    /// A kernel outcome as a value or the stop that ended it. A bound, deadline
    /// or cancellation is [`ProbabilityDocumentError::Stopped`]; a semantic
    /// refusal is `Malformed`, never a stop.
    ///
    /// # Errors
    ///
    /// The stop record, or `Malformed` for a semantic refusal or a physical
    /// allocation failure.
    pub fn finish<T>(&self, outcome: Outcome<T>) -> Result<T, ProbabilityDocumentError> {
        match outcome {
            Outcome::Completed(value) => Ok(value),
            Outcome::Stopped(stop) => match self.exec.stop_record(stop) {
                Ok(record) => Err(ProbabilityDocumentError::Stopped(record)),
                Err(_) => Err(ProbabilityDocumentError::Malformed),
            },
        }
    }

    /// The kernel bounds of this check, for operations that take them directly.
    #[must_use]
    pub fn bounds(&self) -> &Bounds {
        &self.bounds.bounds
    }

    /// The working storage of this check.
    #[must_use]
    pub fn storage(&self) -> &StorageBudget {
        &self.bounds.storage
    }

    /// The route context that builds a stop record from a kernel stop.
    #[must_use]
    pub fn exec(&self) -> &Exec<'a> {
        &self.exec
    }
}
