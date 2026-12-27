// SPDX-License-Identifier: AGPL-3.0-or-later
//! Parallel member selection and provably exact integer reduction.

use std::sync::LazyLock;

use filament_exact::{
    length_amount, Bounds, EffectiveId, ObjectReference, Stop, StorageBudget, Value, ValueType,
};
use filament_semantic_value::declaration::TypeEnvironment;
use fsl_eval::value::{IntegerColumn, IntegerSubtotal};
use ix_trace_rs::implements;
use rayon::prelude::*;
use rayon::{ThreadPool, ThreadPoolBuilder};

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

#[cfg(feature = "test-support")]
std::thread_local! {
    static SERIAL: std::cell::Cell<bool> = const { std::cell::Cell::new(false) };
}

/// Use the canonical JIT population operations for a matched test baseline.
#[cfg(feature = "test-support")]
pub fn with_serial_population_for_test<T>(run: impl FnOnce() -> T) -> T {
    SERIAL.with(|serial| {
        struct Restore<'a>(&'a std::cell::Cell<bool>, bool);
        impl Drop for Restore<'_> {
            fn drop(&mut self) {
                self.0.set(self.1);
            }
        }
        let _restore = Restore(serial, serial.replace(true));
        run()
    })
}

fn population_pool(rows: usize) -> Option<&'static ThreadPool> {
    #[cfg(feature = "test-support")]
    if SERIAL.get() {
        return None;
    }
    if rows < MIN_PARALLEL_ROWS {
        return None;
    }
    POOL.as_ref()
}

/// Select the complete population's members that conform to `target`.
///
/// The caller admits closure, coverage and bounds before calling this helper.
/// The input slice is the row-to-object map. The temporary Boolean column uses
/// its row order, so independently evaluated membership cannot reorder output.
///
/// # Errors
/// Returns the native cancellation stop at the calling operation.
#[implements("FR-1077-AC-1", "FR-1077-AC-3")]
pub(super) fn select_named_population_members(
    members: &[ObjectReference],
    target: &EffectiveId,
    types: &TypeEnvironment,
    bounds: &Bounds,
    storage: &StorageBudget,
) -> Result<Vec<Value>, Stop> {
    select(
        members,
        target,
        types,
        bounds,
        storage,
        population_pool(members.len()),
    )
}

fn select(
    members: &[ObjectReference],
    target: &EffectiveId,
    types: &TypeEnvironment,
    bounds: &Bounds,
    storage: &StorageBudget,
    pool: Option<&ThreadPool>,
) -> Result<Vec<Value>, Stop> {
    // Each row reads the admitted type closure. If a speculative read
    // stops, replay the canonical walk after releasing the column.
    let conforms = |reference: &ObjectReference| {
        bounds.poll()?;
        types.conforms(reference.object_type(), target, bounds, storage)
    };

    if let Some(pool) = pool {
        if let Some(selected) = select_parallel(members, bounds, storage, pool, conforms) {
            return Ok(selected);
        }
    }

    let mut selected = Vec::new();
    for reference in members {
        if conforms(reference)? {
            selected.push(Value::Reference(reference.clone()));
        }
    }
    Ok(selected)
}

fn select_parallel(
    members: &[ObjectReference],
    bounds: &Bounds,
    storage: &StorageBudget,
    pool: &ThreadPool,
    conforms: impl Fn(&ObjectReference) -> Result<bool, Stop> + Sync,
) -> Option<Vec<Value>> {
    let _lease = storage.reserve(length_amount(members.len())).ok()?;
    let mut column: Vec<u8> = Vec::new();
    column.try_reserve_exact(members.len()).ok()?;
    column.resize(members.len(), 0);

    pool.install(|| {
        column
            .par_iter_mut()
            .zip(members.par_iter())
            .try_for_each(|(included, reference)| {
                *included = u8::from(conforms(reference)?);
                Ok::<(), Stop>(())
            })
    })
    .ok()?;

    let mut selected = Vec::new();
    for (included, reference) in column.into_iter().zip(members) {
        bounds.poll().ok()?;
        if included != 0 {
            selected.push(Value::Reference(reference.clone()));
        }
    }
    Some(selected)
}

/// A signed machine-word sum only if every possible partial sum stays within
/// the kernel's integer and declared result bounds. The source elements have
/// already been admitted and the lowering proved that the body is the binder.
pub(super) fn direct_integer_sum(
    elements: &[Value],
    value_type: &ValueType,
    bounds: &Bounds,
) -> Option<i64> {
    let column = IntegerColumn::scalars(elements);
    column.exact_total(reduce_integer_column(column, bounds)?, value_type, bounds)
}

pub(super) fn reduce_integer_column<'a>(
    column: IntegerColumn<'a>,
    bounds: &Bounds,
) -> Option<IntegerSubtotal<'a>> {
    population_pool(column.len())?.install(|| reduce_range(column, bounds, 0, column.len()))
}

fn reduce_range<'a>(
    column: IntegerColumn<'a>,
    bounds: &Bounds,
    start: usize,
    end: usize,
) -> Option<IntegerSubtotal<'a>> {
    if bounds.cancel().cause().is_some() {
        return None;
    }
    let rows = end - start;
    if rows <= SUM_CHUNK_ROWS {
        return column.subtotal(start..end);
    }
    let middle = start + rows / 2;
    let (left, right) = rayon::join(
        || reduce_range(column, bounds, start, middle),
        || reduce_range(column, bounds, middle, end),
    );
    left?.join(right?)
}

#[cfg(test)]
mod tests {
    use super::*;
    use filament_exact::{
        Cancel, CancelCause, Integer, NodeKey, ObjectId, OriginalDeclarationKey, PathSegment,
        StorageClass, UniverseId,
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
                    .install(|| reduce_range(column, &bounds, 0, column.len()))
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
    fn population_members_match_serial_in_each_lane_width() {
        let bounds = Bounds::new(default_value_limits(), Cancel::new());
        let storage = StorageBudget::new(StorageClass::Builder, 1 << 20);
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
        let rows: Vec<_> = (0..1025)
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
        assert_members(select(&rows, &target, &types, &bounds, &storage, None).unwrap());

        for lanes in [2, 4] {
            let pool = ThreadPoolBuilder::new().num_threads(lanes).build().unwrap();
            assert_members(select(&rows, &target, &types, &bounds, &storage, Some(&pool)).unwrap());
            assert!(select(&[], &target, &types, &bounds, &storage, Some(&pool))
                .unwrap()
                .is_empty());
            let no_scratch = StorageBudget::new(StorageClass::Builder, 0);
            assert_members(
                select(&rows, &target, &types, &bounds, &no_scratch, Some(&pool)).unwrap(),
            );
            let cancelled = Bounds::new(default_value_limits(), Cancel::new());
            cancelled.cancel().cancel(CancelCause::Requested);
            assert!(matches!(
                select(&rows, &target, &types, &cancelled, &storage, Some(&pool)),
                Err(Stop::Cancelled {
                    cause: CancelCause::Requested
                })
            ));
        }
    }
}
