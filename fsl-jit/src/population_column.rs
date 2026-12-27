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

/// Select the complete population's members that conform to `target`.
///
/// The caller admits closure, coverage and bounds before calling this helper.
/// Conformance and its cancellation checkpoints run in the admitted row order.
///
/// # Errors
/// Returns the original native conformance or cancellation stop.
#[implements("FR-1077-AC-1", "FR-1077-AC-3")]
pub(super) fn select_named_population_members(
    members: &[ObjectReference],
    target: &EffectiveId,
    types: &TypeEnvironment,
    bounds: &Bounds,
    storage: &StorageBudget,
) -> Result<Vec<Value>, Stop> {
    let mut selected = Vec::new();
    for reference in members {
        bounds.poll()?;
        if types.conforms(reference.object_type(), target, bounds, storage)? {
            selected.push(Value::Reference(reference.clone()));
        }
    }
    Ok(selected)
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
    use filament_exact::{
        CancelCause, NodeKey, ObjectId, OriginalDeclarationKey, PathSegment, StorageClass,
        UniverseId,
    };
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

    #[trace("FR-1077-AC-1", "FR-1077-AC-3")]
    #[test]
    fn population_members_keep_canonical_polls_in_each_lane_width() {
        let bounds = Bounds::new(default_value_limits(), Cancel::new());
        let storage = StorageBudget::new(StorageClass::Builder, 1 << 24);
        let types = TypeEnvironment::default();
        let node = |name: &str| {
            NodeKey::construct(
                "example".into(),
                vec![PathSegment::Text(name.into())],
                1,
                &bounds,
                &storage,
            )
            .unwrap()
        };
        let universe = UniverseId::construct(node("root"), &bounds, &storage).unwrap();
        let effective = |name: &str| {
            let original =
                OriginalDeclarationKey::construct("example".into(), name.into(), &bounds, &storage)
                    .unwrap();
            EffectiveId::construct(None, original, &bounds, &storage).unwrap()
        };
        let target = effective("target");
        let other = effective("other");
        let rows: Vec<_> = (0..4096)
            .map(|position| {
                let object =
                    ObjectId::construct(format!("object-{position:04}"), &bounds, &storage)
                        .unwrap();
                let object_type = if position % 3 == 0 { &target } else { &other };
                ObjectReference::construct(
                    universe.clone(),
                    object_type.clone(),
                    object,
                    &bounds,
                    &storage,
                )
                .unwrap()
            })
            .collect();
        let expected: Vec<_> = rows.iter().step_by(3).collect();
        let assert_members = |actual: Vec<Value>| {
            let actual: Vec<_> = actual
                .iter()
                .map(|value| match value {
                    Value::Reference(reference) => reference,
                    _ => panic!("population contains a non-reference"),
                })
                .collect();
            assert_eq!(actual, expected);
        };
        let select =
            |rows, bounds| select_named_population_members(rows, &target, &types, bounds, &storage);
        assert_members(select(&rows, &bounds).unwrap());
        assert!(select(&[], &bounds).unwrap().is_empty());

        let run = |rows: &[ObjectReference], stop_at: Option<usize>| {
            use std::sync::atomic::{AtomicUsize, Ordering};
            use std::sync::{Arc, OnceLock};

            let owner = std::thread::current().id();
            let held = Arc::new(OnceLock::<Cancel>::new());
            let polls = Arc::new(AtomicUsize::new(0));
            let counted = Arc::clone(&polls);
            let observed = Arc::downgrade(&held);
            let baseline_live = storage.live();
            let budget = storage.clone();
            let cancel = Cancel::observing(move || {
                assert_eq!(std::thread::current().id(), owner);
                assert_eq!(budget.live(), baseline_live);
                let poll = counted.fetch_add(1, Ordering::SeqCst) + 1;
                if stop_at == Some(poll) {
                    observed
                        .upgrade()
                        .unwrap()
                        .get()
                        .unwrap()
                        .cancel(CancelCause::Requested);
                }
            });
            assert!(held.set(cancel.clone()).is_ok());
            let observed_bounds = Bounds::new(default_value_limits(), cancel);
            let result =
                select_named_population_members(rows, &target, &types, &observed_bounds, &storage);
            (result, polls.load(Ordering::SeqCst))
        };
        let (_, first_row_polls) = run(&rows[..1], None);
        let (_, second_row_polls) = run(&rows[..2], None);
        let mid_second_row = first_row_polls + 2;
        assert!(
            mid_second_row < second_row_polls,
            "stop falls inside conformance"
        );
        for lanes in [2, 4] {
            let pool = ThreadPoolBuilder::new().num_threads(lanes).build().unwrap();
            let (stopped, polls) = pool.install(|| run(&rows, Some(mid_second_row)));
            assert!(matches!(
                stopped,
                Err(Stop::Cancelled {
                    cause: CancelCause::Requested
                })
            ));
            assert_eq!(polls, mid_second_row);
        }
    }
}
