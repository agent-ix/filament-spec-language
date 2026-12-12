// SPDX-License-Identifier: AGPL-3.0-or-later
//! Source lock suffixes established by exact original zero-duration race laws.

use super::*;
use crate::exact_probabilistic::region::Region;
use fsl_replay_base::probability_certificate::region_key::types::ClockPlace;
use ix_trace_rs::implements;

#[implements("FR-204-AC-45")]
fn lock_places<'fund>(
    region: &Region,
    admission: &mut impl ProbabilityFunding<'fund>,
) -> Result<Vec<ClockPlace>, ProbabilityDocumentError> {
    region.places_with(
        admission,
        |admission, count, seed| {
            let mut places = Vec::new();
            reserve_capacity(admission, &mut places, count)?;
            collection_work(admission, Some(count))?;
            places.resize(count, seed);
            Ok(places)
        },
        |admission| collection_work(admission, Some(1)),
    )
}

impl<'b, 's, 'm, 'a, A, K> Builder<'b, 's, 'm, A, K>
where
    A: FundedProbability<'a>,
    K: FnMut(&Position, &mut A) -> Result<ProbabilityProductKey, ProbabilityDocumentError>,
{
    /// Every original completed race outside `bad` has EXACT elapsed zero:
    /// COMMIT belongs to the strict lawful pre-fire region, not its rounded
    /// corner. Finite tied dispatch creates no delay. An infinite physical
    /// wait requires qualified idle, or an unestablished continuation; both
    /// block this proof. Known operation-free terminal residences are finite.
    /// No fairness, truth bit, chosen policy or numerical SCC is inspected.
    #[implements("FR-204-AC-44", "FR-921-AC-33", "FR-924-AC-10", "FSpec-FR-725-AC-16")]
    #[implements("FR-204-AC-45")]
    pub(super) fn mark_zero_time_locks(&mut self) -> Result<(), Error> {
        if !self.source.dead.is_empty() {
            return Ok(());
        }
        let count = self.source.positions.len();
        let mut bad = Vec::new();
        Self::reserve_capacity(&mut self.admission, &mut bad, count)?;
        Self::collection_work(&mut self.admission, Some(count))?;
        bad.resize(count, false);
        for at in 0..count {
            self.work(1)?;
            if matches!(
                self.source.positions[at].control,
                GeneralLongRunControl::Fire { .. }
            ) {
                let position = &self.source.positions[at];
                let places = lock_places(&position.geometry.region, &mut self.admission)?;
                bad[at] = places.len() != position.geometry.live.len().saturating_add(1)
                    || places.last() != Some(&fsl_replay_base::probability_certificate::region_key::types::ClockPlace::Integer(0));
            }
        }
        for index in 0..self.source.product.edges.len() {
            self.work(1)?;
            let edge = &self.source.product.edges[index];
            if edge.probability > zero() && matches!(edge.choice, ProductAction::IdleObserve) {
                bad[edge.from.index()] = true;
            }
        }
        let bad = support_predecessors(&self.source.product, bad, |_| true, &mut self.admission)?;
        for (at, &is_bad) in bad[..count].iter().enumerate() {
            self.work(1)?;
            let state = ProbStateId(at);
            if !is_bad
                && !self
                    .source
                    .product
                    .decided
                    .iter()
                    .any(|(old, _)| *old == state)
            {
                Self::reserve_capacity(&mut self.admission, &mut self.source.product.decided, 1)?;
                self.source
                    .product
                    .decided
                    .push((state, fsl_eval::probabilistic::MonitorVerdict::Reject));
            }
        }
        Ok(())
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use filament_exact::{CancelCause, Charge, ChargePoint, LimitKind, WorkScope};
    use ix_trace_rs::trace;

    fn mixed_region() -> Region {
        Region::of(
            &[4, 4, 4, 4],
            &[
                ClockPlace::Open {
                    integer: 1,
                    class: 2,
                },
                ClockPlace::Integer(3),
                ClockPlace::Open {
                    integer: 0,
                    class: 1,
                },
                ClockPlace::Saturated,
            ],
        )
        .unwrap()
    }

    #[trace("FR-204-AC-45")]
    #[test]
    fn funded_lock_projection_exact_and_short_storage_keep_original_prefix_and_shape() {
        let region = mixed_region();
        let before = region.clone();
        let prefix = 23;
        let bytes = u64::try_from(4 * std::mem::size_of::<ClockPlace>()).unwrap();
        for short in [false, true] {
            let work = WorkScope::new(crate::timed_world::METER);
            let cancel = Cancel::new();
            let mut meter = work.meter();
            let mut storage = prefix;
            let bound = prefix + bytes - u64::from(short);
            let mut admission =
                ProbabilityKeyAdmission::new(&mut meter, &mut storage, bound, &cancel);
            match (short, lock_places(&region, &mut admission)) {
                (false, Ok(places)) => assert_eq!(
                    places,
                    vec![
                        ClockPlace::Open {
                            integer: 1,
                            class: 2
                        },
                        ClockPlace::Integer(3),
                        ClockPlace::Open {
                            integer: 0,
                            class: 1
                        },
                        ClockPlace::Saturated,
                    ]
                ),
                (
                    true,
                    Err(ProbabilityDocumentError::Limit {
                        limit: ProbabilityDocumentLimit::StorageBytes,
                        bound: actual_bound,
                        actual,
                    }),
                ) => {
                    assert_eq!(actual_bound, bound);
                    assert_eq!(actual, prefix + bytes);
                }
                (_, other) => panic!("native projection storage disposition changed: {other:?}"),
            }
            drop(admission);
            assert_eq!(storage, if short { prefix } else { prefix + bytes });
            assert_eq!(region, before);
        }
    }

    #[trace("FR-204-AC-45")]
    #[test]
    fn funded_lock_projection_first_work_and_deadline_precede_storage() {
        let region = mixed_region();
        let before = region.clone();
        for deadline in [false, true] {
            let mut limits = crate::timed_world::METER;
            limits.work_units = 3;
            let work = WorkScope::new(limits);
            if !deadline {
                work.meter()
                    .charge(Charge::new(ChargePoint::GraphEdge).work(Integer::from(3_u64)))
                    .unwrap();
            }
            let cancel = Cancel::new();
            if deadline {
                cancel.cancel(CancelCause::Deadline);
                cancel.cancel(CancelCause::Requested);
            }
            let mut meter = work.meter();
            let mut storage = 23;
            let mut admission = ProbabilityKeyAdmission::new(&mut meter, &mut storage, 23, &cancel);
            match (deadline, lock_places(&region, &mut admission)) {
                (false, Err(ProbabilityDocumentError::Accounting(error))) => {
                    assert_eq!(error.limit_kind, LimitKind::WorkUnits);
                }
                (true, Err(ProbabilityDocumentError::Cancelled(CancelCause::Deadline))) => {}
                (_, other) => panic!("native work/cancel priority changed: {other:?}"),
            }
            drop(admission);
            assert_eq!(storage, 23, "no output backing storage was admitted");
            assert_eq!(work.consumed_work(), if deadline { 0 } else { 3 });
            assert_eq!(region, before);
        }
    }

    #[trace("FR-204-AC-45")]
    #[test]
    fn funded_lock_projection_initialization_and_partition_stops_keep_spent_storage() {
        let region = mixed_region();
        let before = region.clone();
        let bytes = u64::try_from(4 * std::mem::size_of::<ClockPlace>()).unwrap();
        // One integer member, then two open classes with one member each.
        // Every shortened prefix stops before one of those five native visits.
        for available in [
            1 + bytes,
            1 + bytes + 4,
            1 + bytes + 5,
            1 + bytes + 6,
            1 + bytes + 7,
            1 + bytes + 8,
        ] {
            let mut limits = crate::timed_world::METER;
            // Original capacity owner: record work, then requested-byte work.
            // The count work is admitted before resize; partition visits follow.
            limits.work_units = available;
            let work = WorkScope::new(limits);
            let cancel = Cancel::new();
            let mut meter = work.meter();
            let mut storage = 23;
            let mut admission =
                ProbabilityKeyAdmission::new(&mut meter, &mut storage, 23 + bytes, &cancel);
            assert!(matches!(lock_places(&region, &mut admission),
                Err(ProbabilityDocumentError::Accounting(error))
                    if error.limit_kind == LimitKind::WorkUnits));
            drop(admission);
            assert_eq!(
                storage,
                23 + bytes,
                "local Vec drop never refunds the original prefix"
            );
            assert_eq!(work.consumed_work(), limits.work_units);
            assert_eq!(
                region, before,
                "no partial projection mutates the source region"
            );
        }
    }

    #[trace("FR-204-AC-45")]
    #[test]
    fn original_partition_visit_preserves_late_deadline_and_spent_output() {
        let region = mixed_region();
        let before = region.clone();
        let work = WorkScope::new(crate::timed_world::METER);
        let cancel = Cancel::new();
        let mut meter = work.meter();
        let mut storage = 23;
        let bytes = u64::try_from(4 * std::mem::size_of::<ClockPlace>()).unwrap();
        let mut admission =
            ProbabilityKeyAdmission::new(&mut meter, &mut storage, 23 + bytes, &cancel);
        let mut output = Vec::new();
        reserve_capacity(&mut admission, &mut output, 4).unwrap();
        collection_work(&mut admission, Some(4)).unwrap();
        output.resize(4, ClockPlace::Saturated);
        let spent_work = work.consumed_work();
        let result = region.places_with(
            &mut admission,
            |_, count, seed| {
                assert_eq!(count, output.len());
                assert!(output.iter().all(|place| *place == seed));
                cancel.cancel(CancelCause::Deadline);
                cancel.cancel(CancelCause::Requested);
                Ok(output)
            },
            |admission| collection_work(admission, Some(1)),
        );
        assert!(matches!(
            result,
            Err(ProbabilityDocumentError::Cancelled(CancelCause::Deadline))
        ));
        drop(admission);
        assert_eq!(storage, 23 + bytes);
        assert_eq!(
            work.consumed_work(),
            spent_work,
            "the denied visit charges no later work"
        );
        assert_eq!(region, before);
    }

    #[trace("FR-204-AC-44", "FR-204-AC-45")]
    #[test]
    fn native_fire_lock_scan_keeps_complete_commit_shape_and_exact_zero_test() {
        for (guard, bound, zero_time) in [
            ("self.x = 0 ms", "0", true),
            ("self.x = 1 ms", "1", false),
            ("self.x > 0 ms and self.x < 1 ms", "1", false),
        ] {
            let world = crate::timed_world::world(
                &crate::timed_world::document(&["x"], &[("a", &["x"])]),
                "profile inf = \"filament.temporal.infinite-trace/v1\";\n",
                &format!("{}\n\
                    pre A using v on M::Call::a {{ {guard} }}\n\
                    post APost using v on M::Call::a {{ self.x = 0 ms }}\n\
                    time invariant Bound when {{ true }} {{ self.x <= {bound} ms }}\n\
                    probabilistic Q using inf on M over (c: M::Call) under every scheduler on origin {{\
                    long_run_fraction holds(true) weighted by delay <= rational(1,2) }}\n", crate::timed_world::DENSE),
            );
            let cancel = Cancel::new();
            let work = WorkScope::new(crate::timed_world::METER);
            let system =
                ModelSystem::new_probability_worker(world.request(), work.clone(), &cancel)
                    .unwrap();
            let timed = TimedSystem::new(&system, "M").unwrap();
            let claim = crate::test_claims::claim_ref(world.package.checker_record(), "Q");
            let reference = world.reference("c");
            let instance = system
                .claim_bindings(&claim.over().unwrap().1)
                .unwrap()
                .into_instances()
                .pop()
                .unwrap();
            let limits = ProbabilityDocumentLimits::for_exact(
                &crate::exact_probabilistic::ExactProbLimits::default(),
                system.meter_limits(),
            );
            let mut meter = work.meter().with_cancel(cancel.clone());
            let mut storage = 23;
            let mut admission = ProbabilityKeyAdmission::new(
                &mut meter,
                &mut storage,
                limits.storage_bytes,
                &cancel,
            );
            let grid = super::super::super::grid::derive(
                &timed,
                claim,
                &crate::exact_probabilistic::ExactProbLimits::default(),
                &cancel,
                &mut admission,
            )
            .unwrap();
            let source = every_free_native(
                Subject {
                    timed: &timed,
                    claim,
                    instance: Some(instance),
                    binding: Some(&reference),
                    activation: None,
                    grid: &grid,
                },
                limits,
                &cancel,
                admission,
            )
            .expect("native complete free source including the original lock scan");
            assert!(
                source.dead.is_empty(),
                "the original native loops are fully qualified"
            );
            let mut fires = 0;
            let mut admission = ProbabilityKeyAdmission::new(
                &mut meter,
                &mut storage,
                limits.storage_bytes,
                &cancel,
            );
            for (at, position) in source.positions.iter().enumerate() {
                if !matches!(position.control, GeneralLongRunControl::Fire { .. }) {
                    continue;
                }
                fires += 1;
                let places = lock_places(&position.geometry.region, &mut admission).unwrap();
                assert_eq!(
                    places.len(),
                    position.geometry.live.len() + 1,
                    "real Fire keeps the full live family followed by COMMIT"
                );
                assert_eq!(places.last() == Some(&ClockPlace::Integer(0)), zero_time);
                if guard.contains('>') {
                    assert_eq!(position.geometry.region.caps().last(), Some(&1));
                    assert_eq!(
                        places.as_slice(),
                        &[
                            ClockPlace::Open {
                                integer: 0,
                                class: 1
                            },
                            ClockPlace::Saturated,
                        ],
                        "the strict physical clock is open while cap-one COMMIT is saturated"
                    );
                    assert_eq!(
                        position.geometry.corner.last(),
                        Some(&0),
                        "the clipped zero corner does not prove a zero-duration race"
                    );
                }
                assert_eq!(
                    source
                        .product
                        .decided
                        .iter()
                        .any(|(state, _)| state.index() == at),
                    zero_time,
                    "only the genuine zero-duration cycle is marked locked"
                );
            }
            assert!(
                fires > 0,
                "native owner actually generated a completed Fire law"
            );
            assert_eq!(source.product.decided.is_empty(), !zero_time);
        }
    }
}
