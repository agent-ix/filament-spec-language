// SPDX-License-Identifier: AGPL-3.0-or-later
//! The collection kernels used by the evaluator and its compiled plans.
//!
//! [`Iteration`] leaves body evaluation and provenance with the host. The
//! evaluator's sequence expression drives its own integer binder here.

use filament_exact::{
    evaluate_integer_arithmetic, form, Integer, IntegerArithmetic, Stop, Value, ValueType,
};
pub use fsl_eval_kernel::collections::{
    contains, convert, exact_zero, flatten, is_exact_sum, literal, size, sum_exact, sum_step, Absorbed,
    Finished, Flow, Iteration, OrderedMemberScan, Shape, Spec, ValueCollectionHalt,
};

use crate::context::EvalContext;
use crate::value::stop::{admit_occurrences, into_stop};

impl fsl_eval_kernel::collections::Scope for EvalContext<'_> {
    fn bounds(&self) -> &filament_exact::Bounds {
        EvalContext::bounds(self)
    }

    fn builder(&self) -> &filament_exact::StorageBudget {
        EvalContext::builder(self)
    }
}

/// A `seq(i in low .. high: e)` in progress (FR-139).
#[derive(Debug)]
pub struct Sequence {
    /// The integer the next element binds.
    pub next: Integer,
    /// The last integer.
    pub high: Integer,
    /// Whether an element's body result is awaited.
    pub awaiting: bool,
    /// The results so far.
    pub results: Vec<Value>,
}

impl Sequence {
    /// A sequence over `low .. high`.
    #[must_use]
    pub(crate) fn new(low: Integer, high: Integer) -> Self {
        Self {
            next: low,
            high,
            awaiting: false,
            results: Vec::new(),
        }
    }

    /// Absorb the awaited result, if any, then yield the next integer to
    /// bind, or `None` when the sequence is done (empty when `high < low`).
    /// The results held, with the element about to be visited, are admitted
    /// against the occurrence bound, which also observes cancellation.
    ///
    /// # Errors
    /// The kernel's stop.
    pub(crate) fn step(
        &mut self,
        result: Option<Value>,
        ctx: &EvalContext<'_>,
    ) -> Result<Option<Integer>, Stop> {
        if self.awaiting {
            self.awaiting = false;
            if let Some(element) = result {
                self.results.push(element);
            }
        }
        if self.next > self.high {
            return Ok(None);
        }
        let (bounds, storage) = (ctx.bounds(), ctx.builder());
        admit_occurrences(
            bounds,
            u64::try_from(self.results.len())
                .unwrap_or(u64::MAX)
                .saturating_add(1),
        )?;
        let bound = self.next.checked_copy(bounds, storage)?;
        self.next = into_stop(evaluate_integer_arithmetic(
            IntegerArithmetic::Add(&self.next, &Integer::one()),
            None,
            bounds,
            storage,
        ))?;
        self.awaiting = true;
        Ok(Some(bound))
    }

    /// The collection of the results.
    ///
    /// # Errors
    /// The kernel's stop, or a fault for a node of the wrong type.
    pub(crate) fn finish(
        self,
        value_type: &ValueType,
        ctx: &EvalContext<'_>,
    ) -> Result<Value, ValueCollectionHalt> {
        let ValueType::Collection(result_type) = value_type else {
            return Err(ValueCollectionHalt::Fault("seq-collection-result-expected"));
        };
        Ok(into_stop(form(
            result_type,
            self.results,
            ctx.bounds(),
            ctx.builder(),
        ))?)
    }
}
