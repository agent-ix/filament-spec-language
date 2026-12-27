// SPDX-License-Identifier: AGPL-3.0-or-later
//! Canonical membership selection and parallel integer sum proofs.

use std::cell::Cell;
use std::sync::LazyLock;

use filament_eval::CallFailure;
use filament_exact::{
    Bounds, Cancel, CollectionValue, EffectiveId, Integer, ObjectReference, Stop, StorageBudget,
    Value, ValueLimits, ValueType,
};
use filament_semantic_value::declaration::TypeEnvironment;
use fsl_eval::value::{ClauseEvaluation, IntegerColumn, IntegerSubtotal, NamedSumObserver};
use ix_trace_rs::implements;
use rayon::{ThreadPool, ThreadPoolBuilder};

use crate::PopulationColumnAssessment;

const MIN_PARALLEL_ROWS: usize = 4096;
const SUM_CHUNK_ROWS: usize = 1024;
const MAX_WORKERS: usize = 4;

static POOL: LazyLock<Option<ThreadPool>> = LazyLock::new(|| {
    let workers = std::thread::available_parallelism()
        .ok()?
        .get()
        .min(MAX_WORKERS);
    if workers == 1 {
        return None;
    }
    ThreadPoolBuilder::new().num_threads(workers).build().ok()
});

fn population_pool(rows: usize) -> Option<&'static ThreadPool> {
    if rows < MIN_PARALLEL_ROWS {
        return None;
    }
    POOL.as_ref()
}

/// Verify a completed native scalar sum with a bounded parallel column proof.
///
/// Pass an already admitted collection, the caller's already-completed
/// authoritative sum and the proof's private cancellation handle. `None`
/// means the proof was unavailable or cancelled.
#[implements("FR-1077-AC-2")]
pub fn verify_scalar_population_sum(
    input: &CollectionValue,
    result: &Integer,
    domain: &ValueType,
    limits: &ValueLimits,
    cancel: &Cancel,
) -> Option<bool> {
    let column = IntegerColumn::scalars(input.elements());
    let total = project_integer_sum(column, domain, limits, cancel)?;
    Some(Integer::from(total) == *result)
}

fn project_integer_sum(
    column: IntegerColumn<'_>,
    domain: &ValueType,
    limits: &ValueLimits,
    cancel: &Cancel,
) -> Option<i64> {
    let pool = population_pool(column.len())?;
    let proof = pool.install(|| reduce_range(column, cancel, 0, column.len()))?;
    if cancel.cause().is_some() {
        return None;
    }
    let bounds = Bounds::new(*limits, Cancel::new());
    column.exact_total(proof, domain, &bounds)
}

pub(super) struct CpuSumObserver<'a> {
    cancel: &'a Cancel,
    total: Cell<Option<i64>>,
    verified: Cell<Option<bool>>,
}

impl<'a> CpuSumObserver<'a> {
    pub(super) fn new(cancel: &'a Cancel) -> Self {
        Self {
            cancel,
            total: Cell::new(None),
            verified: Cell::new(None),
        }
    }

    pub(super) fn finish(
        self,
        native: Result<ClauseEvaluation, CallFailure>,
    ) -> PopulationColumnAssessment {
        let completed = native
            .as_ref()
            .ok()
            .and_then(ClauseEvaluation::completed_boolean)
            .is_some();
        PopulationColumnAssessment {
            native,
            projected: self.total.get(),
            verified: if completed && self.cancel.cause().is_none() {
                self.verified.get()
            } else {
                None
            },
        }
    }
}

impl NamedSumObserver for CpuSumObserver<'_> {
    fn ineligible(&self) {}

    fn projected(&self, column: IntegerColumn<'_>, domain: &ValueType, limits: &ValueLimits) {
        self.total
            .set(project_integer_sum(column, domain, limits, self.cancel));
    }

    fn settled(&self, value: &Integer) {
        self.verified
            .set(self.total.get().map(|total| Integer::from(total) == *value));
    }
}

fn reduce_range<'a>(
    column: IntegerColumn<'a>,
    cancel: &Cancel,
    start: usize,
    end: usize,
) -> Option<IntegerSubtotal<'a>> {
    if cancel.cause().is_some() {
        return None;
    }
    let rows = end - start;
    if rows <= SUM_CHUNK_ROWS {
        return column.subtotal(start..end);
    }
    let middle = start + rows / 2;
    let (left, right) = rayon::join(
        || reduce_range(column, cancel, start, middle),
        || reduce_range(column, cancel, middle, end),
    );
    left?.join(right?)
}

#[cfg(test)]
mod tests {
    use super::*;
    use filament_exact::StorageClass;
    use fsl_foundation::setting::default_value_limits;
    use ix_trace_rs::trace;

    #[trace("FR-1077-AC-2")]
    #[test]
    fn parallel_sum_proves_every_partial_bound() {
        let bounds = Bounds::new(default_value_limits(), Cancel::new());
        let storage = StorageBudget::new(StorageClass::Builder, 4096);
        let bounded = ValueType::Int(
            filament_exact::IntegerInterval::construct(
                Integer::from(-3_i64),
                Integer::from(3_i64),
                &bounds,
                &storage,
            )
            .unwrap(),
        );
        let integers = |words: &[i64]| {
            words
                .iter()
                .copied()
                .map(|word| Value::Integer(Integer::from(word)))
                .collect::<Vec<_>>()
        };
        let input = (0..4096)
            .map(|position| if position % 2 == 0 { 3 } else { -2 })
            .collect::<Vec<_>>();
        let cases: [(&[i64], &ValueType, Option<i64>); 6] = [
            (&input, &ValueType::Integer, Some(2048)),
            (&[i64::MIN, i64::MAX], &ValueType::Integer, Some(-1)),
            (&[i64::MAX, 1, -1], &ValueType::Integer, None),
            (&[3, 1, -1], &bounded, None),
            (&[2, -1, 1], &bounded, Some(2)),
            (&[], &bounded, None),
        ];
        for lanes in [2, 4] {
            let pool = ThreadPoolBuilder::new().num_threads(lanes).build().unwrap();
            for (words, value_type, expected) in cases {
                let values = integers(words);
                let column = IntegerColumn::scalars(&values);
                let actual = pool
                    .install(|| reduce_range(column, bounds.cancel(), 0, column.len()))
                    .and_then(|proof| column.exact_total(proof, value_type, &bounds));
                assert_eq!(actual, expected);
            }
        }
    }

    #[trace("FR-1077-AC-2")]
    #[test]
    fn parallel_sum_preserves_native_intermediate_width_stop() {
        use filament_exact::{LimitKind, Needed};
        use fsl_eval::context::{EvalContext, ROUTE_STORAGE_SETTINGS};
        use fsl_eval::value::collections::{sum_exact, ValueCollectionHalt};

        let cases = [7_i64, 1, -1].map(|word| Value::Integer(Integer::from(word)));
        let mut limits = default_value_limits();
        limits.integer_bits = 3;
        let bounds = Bounds::new(limits, Cancel::new());
        let column = IntegerColumn::scalars(&cases);
        let proof = column.subtotal(0..column.len()).unwrap();
        assert_eq!(
            column.exact_total(proof, &ValueType::Integer, &bounds),
            None
        );

        let ctx = EvalContext::route_root(&bounds, Default::default(), ROUTE_STORAGE_SETTINGS);
        let [seed, next, _] = cases;
        let (total, _) = sum_exact(&ValueType::Integer, None, seed, &ctx)
            .unwrap()
            .unwrap();
        let stop = sum_exact(&ValueType::Integer, Some(total), next, &ctx).unwrap();
        assert!(matches!(
            stop,
            Err(ValueCollectionHalt::Stop(Stop::ValueLimit {
                limit: LimitKind::IntegerBits,
                bound: 3,
                needed: Needed::Exact(4),
            }))
        ));
    }
}
