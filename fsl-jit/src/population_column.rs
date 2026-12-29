// SPDX-License-Identifier: AGPL-3.0-or-later
//! Canonical membership selection and parallel integer sum proofs.

use std::cell::Cell;
use std::sync::LazyLock;

use filament_eval::CallFailure;
use filament_exact::{Bounds, Cancel, CollectionValue, Integer, ValueLimits, ValueType};
use fsl_eval::value::{ClauseEvaluation, IntegerColumn, IntegerSubtotal, NamedSumObserver};
use fsl_foundation::campaign_workers::WorkerTeam;
use ix_trace_rs::implements;

use crate::PopulationColumnAssessment;

const MIN_PARALLEL_ROWS: usize = 4096;
const SUM_CHUNK_ROWS: usize = 1024;
const MAX_WORKERS: usize = 4;

struct PopulationWorkers {
    team: WorkerTeam,
    width: usize,
}

static WORKERS: LazyLock<Option<PopulationWorkers>> = LazyLock::new(|| {
    let width = std::thread::available_parallelism()
        .ok()?
        .get()
        .min(MAX_WORKERS);
    if width == 1 {
        return None;
    }
    let team = WorkerTeam::new(width).ok()?;
    Some(PopulationWorkers { team, width })
});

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
    if column.len() < MIN_PARALLEL_ROWS {
        return None;
    }
    let workers = WORKERS.as_ref()?;
    let proof = reduce_column(column, cancel, workers)?;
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

fn reduce_column<'a>(
    column: IntegerColumn<'a>,
    cancel: &Cancel,
    workers: &PopulationWorkers,
) -> Option<IntegerSubtotal<'a>> {
    let mut slots: [Option<IntegerSubtotal<'a>>; MAX_WORKERS] = std::array::from_fn(|_| None);
    let mut proof: Option<IntegerSubtotal<'a>> = None;
    for base in (0..column.len()).step_by(workers.width * SUM_CHUNK_ROWS) {
        let chunks = (column.len() - base)
            .div_ceil(SUM_CHUNK_ROWS)
            .min(workers.width);
        let window = &mut slots[..chunks];
        workers.team.fill(window, |ordinal| {
            if cancel.cause().is_some() {
                return None;
            }
            let start = base + ordinal * SUM_CHUNK_ROWS;
            let end = start.saturating_add(SUM_CHUNK_ROWS).min(column.len());
            column.subtotal(start..end)
        });
        // Join only adjacent ranges in canonical order, after workers return.
        for slot in window {
            let subtotal = slot.take()?;
            proof = Some(match proof {
                Some(previous) => previous.join(subtotal)?,
                None => subtotal,
            });
        }
    }
    proof
}

#[cfg(test)]
mod tests {
    use super::*;
    use filament_exact::{Stop, StorageBudget, StorageClass, Value};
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
        let mut uneven = input.clone();
        uneven.push(3);
        let cases: [(&[i64], &ValueType, Option<i64>); 7] = [
            (&input, &ValueType::Integer, Some(2048)),
            (&uneven, &ValueType::Integer, Some(2051)),
            (&[i64::MIN, i64::MAX], &ValueType::Integer, Some(-1)),
            (&[i64::MAX, 1, -1], &ValueType::Integer, None),
            (&[3, 1, -1], &bounded, None),
            (&[2, -1, 1], &bounded, Some(2)),
            (&[], &bounded, None),
        ];
        for width in [2, 4] {
            let workers = PopulationWorkers {
                team: WorkerTeam::new(width).unwrap(),
                width,
            };
            for (words, value_type, expected) in cases {
                let values = integers(words);
                let column = IntegerColumn::scalars(&values);
                let actual = reduce_column(column, bounds.cancel(), &workers)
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
