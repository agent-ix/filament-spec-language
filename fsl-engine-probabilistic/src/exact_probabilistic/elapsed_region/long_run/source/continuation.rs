// SPDX-License-Identifier: AGPL-3.0-or-later
//! Original model-source locks attached only to actual Ready positions.

use super::*;
use crate::exact_probabilistic::route::ProbabilityOperations;
use filament_exact::WorkScope;

impl Source {
    /// Fill a missing continuation domain with independently established model
    /// source locks. `needed` only selects work; it proves no lock. The full
    /// model-source graph keeps every original positive-support alternative.
    /// Existing causal Free-prefix qualification and all source edges remain
    /// unchanged. In particular an expired mandatory Free plan is never made
    /// legal by a lock of its earlier Ready position.
    #[allow(
        clippy::too_many_arguments,
        reason = "Borrow the existing physical source, grid and original caller accounting owners."
    )]
    #[implements("FR-204-AC-44", "FR-204-AC-45", "FR-921-AC-33")]
    pub fn mark_ready_source_locks<N: ProbabilityOperations>(
        &mut self,
        timed: &TimedSystem<'_, '_>,
        claim: fsl_semantics::source::ClaimRef<'_>,
        grid: &super::super::Grid,
        needed: &[bool],
        limits: &crate::exact_probabilistic::ExactProbLimits,
        work: &WorkScope,
        storage: &mut u64,
        storage_bound: u64,
        cancel: &Cancel,
        operations: N,
    ) -> Result<bool, Error> {
        if needed.len() != self.positions.len() {
            return Err(ProbabilityDocumentError::MalformedMember("state").into());
        }
        {
            let mut meter = work.meter();
            let mut admission = operations.admission(
                &mut meter,
                storage,
                storage_bound.min(limits.document.storage_bytes),
                cancel,
            );
            admission
                .work(
                    u64::try_from(self.positions.len())
                        .unwrap_or(u64::MAX)
                        .saturating_mul(
                            u64::try_from(self.product.decided.len())
                                .unwrap_or(u64::MAX)
                                .saturating_add(1),
                        ),
                )
                .map_err(|_| admission.refusal(ModelKeyError::Denied))?;
        }
        let ready = |at: usize| {
            needed[at]
                && matches!(
                    self.positions[at].control,
                    GeneralLongRunControl::Ready { .. }
                )
                && self.positions[at].tail == DigitalTail::Running
                && self.positions[at].selected.is_none()
                && self.positions[at].pending.is_none()
                && !self.physical_locks.iter().any(|state| state.index() == at)
        };
        if !(0..self.positions.len()).any(ready) {
            return Ok(false);
        }
        let source = match self.continuation.take() {
            Some(source) => source,
            None => match super::super::super::SourceGraph::build_admitted(
                timed.system(),
                claim,
                limits,
                work,
                storage,
                storage_bound,
                cancel,
                operations,
            ) {
                Ok(source) => source,
                Err(ProductRefusal::TimedFormShape { .. }) => {
                    let mut meter = work.meter();
                    let mut admission = operations.admission(
                        &mut meter,
                        storage,
                        storage_bound.min(limits.document.storage_bytes),
                        cancel,
                    );
                    return self.mark_ready_persistent_locks(timed, &mut admission);
                }
                Err(error) => return Err(Error::Product(error)),
            },
        };
        let source = &*self.continuation.insert(source);
        let mut meter = work.meter();
        let mut admission = operations.admission(
            &mut meter,
            storage,
            storage_bound.min(limits.document.storage_bytes),
            cancel,
        );
        let mut changed = false;
        for at in 0..self.positions.len() {
            admission
                .work(
                    u64::try_from(self.product.decided.len())
                        .unwrap_or(u64::MAX)
                        .saturating_add(1),
                )
                .map_err(|_| admission.refusal(ModelKeyError::Denied))?;
            let position = &self.positions[at];
            if !needed[at]
                || !matches!(position.control, GeneralLongRunControl::Ready { .. })
                || position.tail != DigitalTail::Running
                || position.selected.is_some()
                || position.pending.is_some()
                || self.physical_locks.iter().any(|state| state.index() == at)
            {
                continue;
            }
            if source
                .is_locked_region_admitted(
                    timed,
                    &position.model,
                    grid,
                    &position.geometry.region,
                    &position.geometry.live,
                    &mut admission,
                )
                .map_err(Error::Product)?
                != Some(true)
            {
                continue;
            }
            reserve_capacity(&mut admission, &mut self.physical_locks, 1)?;
            self.physical_locks.push(ProbStateId(at));
            if !self
                .product
                .decided
                .iter()
                .any(|(old, _)| old.index() == at)
            {
                reserve_capacity(&mut admission, &mut self.product.decided, 1)?;
                self.product.decided.push((
                    ProbStateId(at),
                    fsl_eval::probabilistic::MonitorVerdict::Reject,
                ));
            }
            changed = true;
        }
        if changed {
            admission
                .work(
                    u64::try_from(self.dead.len())
                        .unwrap_or(u64::MAX)
                        .saturating_mul(
                            u64::try_from(self.product.decided.len())
                                .unwrap_or(u64::MAX)
                                .saturating_add(1),
                        ),
                )
                .map_err(|_| admission.refusal(ModelKeyError::Denied))?;
            let decided = &self.product.decided;
            self.dead
                .retain(|state| !decided.iter().any(|(known, _)| known == state));
        }
        if changed {
            Ok(true)
        } else {
            self.mark_ready_persistent_locks(timed, &mut admission)
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use ix_trace_rs::trace;

    fn world(reset: bool) -> crate::timed_world::World {
        crate::timed_world::world(
            &crate::timed_world::document(&["x"], &[("pulse", if reset { &["x"][..] } else { &[][..] })]),
            "profile inf = \"filament.temporal.infinite-trace/v1\";\n",
            &format!("{}\n\
                pre Pulse using v on M::Call::pulse {{ self.x > 0 ms }}\n\
                post Pulsed using v on M::Call::pulse {{ {} }}\n\
                time invariant Bounded when {{ true }} {{ self.x < 1 ms }}\n\
                probabilistic Q using inf on M over (c: M::Call) under every scheduler on origin {{\
                long_run_fraction holds(c.x <= rational(1,2) ms) weighted by delay >= rational(1,2) }}\n",
                crate::timed_world::DENSE, if reset { "self.x = 0 ms" } else { "true" }),
        )
    }

    #[allow(
        clippy::type_complexity,
        reason = "The real source fixture lends its original owners directly to each test."
    )]
    fn with_source(
        world: crate::timed_world::World,
        check: impl FnOnce(
            &TimedSystem<'_, '_>,
            fsl_replay::ClaimRef<'_>,
            &super::super::super::Grid,
            &mut Source,
            &WorkScope,
            &Cancel,
            &crate::exact_probabilistic::ExactProbLimits,
            &mut u64,
        ),
    ) {
        let original = world.system();
        let work = WorkScope::new(original.meter_limits());
        let cancel = Cancel::new();
        let system = original
            .scoped_probability_worker(work.clone(), &cancel)
            .unwrap();
        let claim = crate::test_claims::claim_ref(world.package.checker_record(), "Q");
        let timed = TimedSystem::for_subject(&system, &claim.subject()).unwrap();
        let mut limits = crate::exact_probabilistic::ExactProbLimits::default();
        limits.document.storage_bytes = 1 << 28;
        let document = ProbabilityDocumentLimits::for_exact(&limits, system.meter_limits());
        let reference = world.reference("c");
        let instance = system
            .claim_bindings(&claim.over().unwrap().1)
            .unwrap()
            .into_instances()
            .pop()
            .unwrap();
        let mut meter = work.meter();
        let mut storage = 0;
        let mut admission =
            ProbabilityKeyAdmission::new(&mut meter, &mut storage, document.storage_bytes, &cancel);
        let grid =
            super::super::super::grid::derive(&timed, claim, &limits, &cancel, &mut admission)
                .unwrap();
        let mut source = super::super::every_free_native(
            super::super::Subject {
                timed: &timed,
                claim,
                instance: Some(instance),
                binding: Some(&reference),
                activation: None,
                grid: &grid,
            },
            document,
            &cancel,
            admission,
        )
        .unwrap();
        check(
            &timed,
            claim,
            &grid,
            &mut source,
            &work,
            &cancel,
            &limits,
            &mut storage,
        );
    }

    #[trace("FR-204-AC-44", "FR-204-AC-45", "FR-877-AC-17")]
    #[test]
    fn general_actual_ready_bounded_positive_zeno_source_gets_only_original_ready_lock_facts() {
        with_source(
            world(false),
            |timed, claim, grid, source, work, cancel, limits, storage| {
                let root = source.product.initial[0].2;
                let old = source
                    .product
                    .decided
                    .iter()
                    .map(|(state, _)| state.index())
                    .collect::<BTreeSet<_>>();
                assert!(
                    !old.contains(&root.index()),
                    "positive original races are outside the exact-zero suffix proof"
                );
                assert_eq!(
                    grid.scale, 2,
                    "the clock-P denominator refines the model-only source grid"
                );
                let edges = source.product.edges.len();
                let states = source.product.states.len();
                let needed = vec![true; states];
                assert!(source
                    .mark_ready_source_locks(
                        timed,
                        claim,
                        grid,
                        &needed,
                        limits,
                        work,
                        storage,
                        limits.document.storage_bytes,
                        cancel
                    , crate::exact_probabilistic::route::native_test_operations::TestProbabilityOperations)
                    .unwrap());
                assert!(source
                    .product
                    .decided
                    .iter()
                    .any(|(state, value)| *state == root
                        && *value == fsl_eval::probabilistic::MonitorVerdict::Reject));
                assert_eq!(source.product.edges.len(), edges);
                assert_eq!(source.product.states.len(), states);
                for (state, _) in &source.product.decided {
                    if !old.contains(&state.index()) {
                        assert!(matches!(
                            source.positions[state.index()].control,
                            GeneralLongRunControl::Ready { .. }
                        ));
                        assert_eq!(source.positions[state.index()].tail, DigitalTail::Running);
                    }
                }
            },
        );
    }

    fn bounded_world(first: &str, second: &str) -> crate::timed_world::World {
        crate::timed_world::world(
            &crate::timed_world::document(&["x"], &[]),
            "profile inf = \"filament.temporal.infinite-trace/v1\";\n",
            &format!("{}\n\
                time invariant First when {{ true }} {{ self.x {first} 3 ms }}\n\
                time invariant Second when {{ true }} {{ self.x {second} 5 ms }}\n\
                probabilistic Q using inf on M over (c: M::Call) under every scheduler on origin {{\
                long_run_fraction holds(c.x <= rational(1,2) ms) weighted by delay >= rational(1,2) }}\n",
                crate::timed_world::DENSE),
        )
    }

    /// The tightest bound is what stops time. `x < 3 ms` is never attained, so
    /// a looser closed `x <= 5 ms` does not make the state a persistent lock.
    #[trace("FR-204-AC-44")]
    #[test]
    fn a_persistent_lock_needs_its_tightest_bound_attained() {
        for (first, second, locked) in [("<", "<=", false), ("<=", "<", true), ("<=", "<=", true)] {
            with_source(
                bounded_world(first, second),
                |timed, _claim, _grid, source, work, cancel, limits, storage| {
                    let root = source.product.initial[0].2;
                    let mut meter = work.meter();
                    let mut admission = ProbabilityKeyAdmission::new(
                        &mut meter,
                        storage,
                        limits.document.storage_bytes,
                        cancel,
                    );
                    source
                        .mark_ready_persistent_locks(timed, &mut admission)
                        .unwrap();
                    assert_eq!(
                        source
                            .product
                            .decided
                            .iter()
                            .any(|(state, _)| *state == root),
                        locked,
                        "x {first} 3 ms with x {second} 5 ms"
                    );
                },
            );
        }
    }

    /// Another clock's strict bound stops time too: `x <= 5 ms` closed on the
    /// witness clock does not make the state a persistent lock while `y < 1 ms`
    /// is only approached. The same two closed bounds are attained.
    #[trace("FR-204-AC-44")]
    #[test]
    fn a_persistent_lock_needs_every_clocks_tightest_bound_attained() {
        for (second, locked) in [("<", false), ("<=", true)] {
            let world = crate::timed_world::world(
                &crate::timed_world::document(&["x", "y"], &[]),
                "profile inf = \"filament.temporal.infinite-trace/v1\";\n",
                &format!("{}\n\
                    time invariant First when {{ true }} {{ self.x <= 5 ms }}\n\
                    time invariant Second when {{ true }} {{ self.y {second} 1 ms }}\n\
                    probabilistic Q using inf on M over (c: M::Call) under every scheduler on origin {{\
                    long_run_fraction holds(c.x <= rational(1,2) ms) weighted by delay >= rational(1,2) }}\n",
                    crate::timed_world::DENSE),
            );
            with_source(
                world,
                |timed, _claim, _grid, source, work, cancel, limits, storage| {
                    let root = source.product.initial[0].2;
                    let mut meter = work.meter();
                    let mut admission = ProbabilityKeyAdmission::new(
                        &mut meter,
                        storage,
                        limits.document.storage_bytes,
                        cancel,
                    );
                    source
                        .mark_ready_persistent_locks(timed, &mut admission)
                        .unwrap();
                    assert_eq!(
                        source
                            .product
                            .decided
                            .iter()
                            .any(|(state, _)| *state == root),
                        locked,
                        "x <= 5 ms with y {second} 1 ms"
                    );
                },
            );
        }
    }

    #[trace("FR-204-AC-44", "FR-204-AC-45", "FR-877-AC-17")]
    #[test]
    fn general_actual_ready_source_with_positive_reset_divergence_is_not_a_lock() {
        with_source(
            world(true),
            |timed, claim, grid, source, work, cancel, limits, storage| {
                let root = source.product.initial[0].2;
                let needed = vec![true; source.product.states.len()];
                source
                    .mark_ready_source_locks(
                        timed,
                        claim,
                        grid,
                        &needed,
                        limits,
                        work,
                        storage,
                        limits.document.storage_bytes,
                        cancel,
                     crate::exact_probabilistic::route::native_test_operations::TestProbabilityOperations)
                    .unwrap();
                assert!(!source.product.decided.iter().any(|(state, _)| *state == root),
                "repeated positive reset races have a genuinely divergent original continuation");
            },
        );
    }

    #[trace("FR-204-AC-44", "FR-204-AC-45", "FR-877-AC-17")]
    #[test]
    fn general_ready_retry_keeps_its_probability_zero_divergent_continuation() {
        let mut package: serde_json::Value = serde_json::from_slice(&crate::timed_world::document(
            &["x"],
            &[("retry", &["phase", "x"])],
        ))
        .unwrap();
        package["types"][1]["operations"][0]["params"] = serde_json::json!([{
            "identity": crate::timed_world::ident("Call/retry/again"),
            "name": "again", "typeRef": "ix://filament/native/Boolean", "presence": "required", "nullable": false,
            "defaultKind": "none", "multiplicity": {"lower": 1, "upper": 1, "ordered": false, "unique": true},
            "origin": {"source": {"sourceIdentity": crate::timed_world::ident("spec"), "path": "spec.fspec",
                "startLine": 1, "startColumn": 1}},
        }]);
        let world = crate::timed_world::world(&serde_json::to_vec(&package).unwrap(),
            "profile inf = \"filament.temporal.infinite-trace/v1\";\n",
            &format!("{}\n\
                pre Retry using v on M::Call::retry {{ self.phase = 0 and self.x >= 1 ms }}\n\
                post Retried using v on M::Call::retry {{\
                    ((again and self.phase = 0) or (not again and self.phase = 1)) and self.x = 0 ms }}\n\
                random M::Call::retry(again) ~ {{ true: 1, false: 1 }};\n\
                time invariant RetryBound when {{ self.phase = 0 }} {{ self.x <= 1 ms }}\n\
                time invariant Locked when {{ self.phase = 1 }} {{ self.x <= 0 ms }}\n\
                probabilistic Q using inf on M over (c: M::Call) under every scheduler on origin {{\
                    long_run_fraction holds(c.phase = 0) weighted by delay <= rational(1,2) }}\n",
                crate::timed_world::DENSE));
        with_source(
            world,
            |timed, claim, grid, source, work, cancel, limits, storage| {
                let root = source.product.initial[0].2;
                assert!(!source
                    .product
                    .decided
                    .iter()
                    .any(|(state, _)| *state == root));
                let needed = vec![true; source.product.states.len()];
                source
                    .mark_ready_source_locks(
                        timed,
                        claim,
                        grid,
                        &needed,
                        limits,
                        work,
                        storage,
                        limits.document.storage_bytes,
                        cancel,
                     crate::exact_probabilistic::route::native_test_operations::TestProbabilityOperations)
                    .unwrap();
                assert!(
                    source.continuation.is_some(),
                    "the separate source proof was actually queried"
                );
                assert!(!source.product.decided.iter().any(|(state, _)| *state == root),
                "each retry continues after one unit with probability 1/2; its probability-zero infinite history still diverges");
            },
        );
    }

    #[trace("FR-204-AC-44", "FR-204-AC-45")]
    #[test]
    fn general_ready_source_qualification_keeps_original_spent_storage_and_late_cancel() {
        for (cancelled, exhausted) in [(false, false), (true, false), (false, true)] {
            with_source(
                world(false),
                |timed, claim, grid, source, work, cancel, limits, storage| {
                    let paid = *storage;
                    let decisions = source.product.decided.len();
                    let needed = vec![true; source.product.states.len()];
                    if cancelled {
                        cancel.cancel(filament_exact::CancelCause::Deadline);
                    }
                    if exhausted {
                        let remaining = timed
                            .system()
                            .meter_limits()
                            .work_units
                            .checked_sub(work.consumed_work())
                            .unwrap();
                        work.meter()
                            .charge(
                                filament_exact::Charge::new(filament_exact::ChargePoint::GraphEdge)
                                    .work(filament_exact::Integer::from(remaining)),
                            )
                            .unwrap();
                    }
                    let result = source.mark_ready_source_locks(
                        timed, claim, grid, &needed, limits, work, storage, paid, cancel,
                     crate::exact_probabilistic::route::native_test_operations::TestProbabilityOperations);
                    if cancelled {
                        assert!(matches!(
                            result,
                            Err(Error::Document(ProbabilityDocumentError::Cancelled(
                                filament_exact::CancelCause::Deadline
                            )))
                        ));
                    } else if exhausted {
                        assert!(matches!(
                            result,
                            Err(Error::Document(ProbabilityDocumentError::Accounting(_)))
                        ));
                    } else {
                        assert!(matches!(result, Err(Error::Product(ProductRefusal::Stopped(
                        crate::exact_probabilistic::ProductStop::Limit {
                            limit: fsl_replay::ModelCheckLimit::CertificateMaxWorkingBytes, value,
                        }))) if value == paid));
                    }
                    assert_eq!(*storage, paid);
                    assert_eq!(source.product.decided.len(), decisions);
                    assert!(source.continuation.is_none());
                },
            );
        }
    }

    #[trace("FR-204-AC-44", "FR-204-AC-45")]
    #[test]
    fn general_persistent_masks_keep_spent_storage_and_first_work_or_deadline() {
        use filament_exact::{CancelCause, Charge, ChargePoint, LimitKind};
        for case in 0..3 {
            with_source(
                world(false),
                |timed, _, _, source, work, cancel, _, storage| {
                    let paid = *storage;
                    let states = source.positions.len();
                    assert!(states > 0);
                    let locks = source.physical_locks.len();
                    let decisions = source.product.decided.len();
                    if case == 1 {
                        let remaining = timed
                            .system()
                            .meter_limits()
                            .work_units
                            .checked_sub(work.consumed_work())
                            .unwrap();
                        work.meter()
                            .charge(
                                Charge::new(ChargePoint::GraphEdge).work(Integer::from(remaining)),
                            )
                            .unwrap();
                    }
                    if case == 2 {
                        cancel.cancel(CancelCause::Deadline);
                    }
                    let bound = paid + u64::try_from(states).unwrap() - 1;
                    let mut meter = work.meter();
                    let mut admission =
                        ProbabilityKeyAdmission::new(&mut meter, storage, bound, cancel);
                    let result = source.mark_ready_persistent_locks(timed, &mut admission);
                    match (case, result) {
                        (
                            0,
                            Err(Error::Document(ProbabilityDocumentError::Limit {
                                limit: ProbabilityDocumentLimit::StorageBytes,
                                bound: actual_bound,
                                actual,
                            })),
                        ) => {
                            assert_eq!(actual_bound, bound);
                            assert_eq!(actual, paid + u64::try_from(states).unwrap());
                        }
                        (1, Err(Error::Document(ProbabilityDocumentError::Accounting(record)))) => {
                            assert_eq!(record.limit_kind, LimitKind::WorkUnits);
                        }
                        (
                            2,
                            Err(Error::Document(ProbabilityDocumentError::Cancelled(
                                CancelCause::Deadline,
                            ))),
                        ) => (),
                        (_, result) => {
                            panic!("the native mask owner retains the first stop: {result:?}")
                        }
                    }
                    drop(admission);
                    assert_eq!(*storage, paid);
                    assert_eq!(source.physical_locks.len(), locks);
                    assert_eq!(source.product.decided.len(), decisions);
                },
            );
        }
    }

    #[trace("FR-204-AC-44", "FR-204-AC-45")]
    #[test]
    fn general_persistent_mask_exact_request_stays_spent_before_the_next_mask() {
        with_source(
            world(false),
            |timed, _, _, source, work, cancel, _, storage| {
                let paid = *storage;
                let states = u64::try_from(source.positions.len()).unwrap();
                assert!(states > 0);
                let locks = source.physical_locks.len();
                let decisions = source.product.decided.len();
                let mut meter = work.meter();
                let mut admission =
                    ProbabilityKeyAdmission::new(&mut meter, storage, paid + states, cancel);
                assert!(matches!(
                    source.mark_ready_persistent_locks(timed, &mut admission),
                    Err(Error::Document(ProbabilityDocumentError::Limit {
                        limit: ProbabilityDocumentLimit::StorageBytes, bound, actual,
                    })) if bound == paid + states && actual == paid + 2 * states
                ));
                drop(admission);
                assert_eq!(*storage, paid + states);
                assert_eq!(source.physical_locks.len(), locks);
                assert_eq!(source.product.decided.len(), decisions);
            },
        );
    }

    #[trace("FR-204-AC-44", "FR-204-AC-45", "FR-877-AC-17")]
    #[test]
    fn general_persistent_result_retention_keeps_native_suffixes_without_duplicate_locks() {
        with_source(
            world(false),
            |timed, _, _, source, work, cancel, limits, storage| {
                let root = source.product.initial[0].2;
                let states = source.product.states.len();
                let edges = source.product.edges.len();
                let mut meter = work.meter();
                let mut admission = ProbabilityKeyAdmission::new(
                    &mut meter,
                    storage,
                    limits.document.storage_bytes,
                    cancel,
                );
                assert!(source
                    .mark_ready_persistent_locks(timed, &mut admission)
                    .unwrap());
                assert!(source.physical_locks.contains(&root));
                assert!(source
                    .product
                    .decided
                    .iter()
                    .any(|(state, verdict)| *state == root
                        && *verdict == fsl_eval::probabilistic::MonitorVerdict::Reject));
                let locks = source.physical_locks.clone();
                let decisions = source.product.decided.clone();
                assert!(!source
                    .mark_ready_persistent_locks(timed, &mut admission)
                    .unwrap());
                assert_eq!(source.physical_locks, locks);
                assert_eq!(source.product.decided, decisions);
                assert_eq!(source.product.states.len(), states);
                assert_eq!(source.product.edges.len(), edges);
                for state in &source.physical_locks {
                    let position = &source.positions[state.index()];
                    assert!(matches!(
                        position.control,
                        GeneralLongRunControl::Ready { .. } | GeneralLongRunControl::Tied { .. }
                    ));
                    assert_eq!(position.tail, DigitalTail::Running);
                    assert!(position.selected.is_none() && position.pending.is_none());
                }
            },
        );
    }

    #[trace("FR-204-AC-45")]
    #[test]
    fn general_native_lock_result_capacity_fits_then_refuses_growth_before_mutation() {
        with_source(
            world(false),
            |timed, _, _, source, work, cancel, limits, storage| {
                let root = source.product.initial[0].2;
                let mut meter = work.meter();
                let mut admission = ProbabilityKeyAdmission::new(
                    &mut meter,
                    storage,
                    limits.document.storage_bytes,
                    cancel,
                );
                source
                    .mark_ready_persistent_locks(timed, &mut admission)
                    .unwrap();
                assert!(source.physical_locks.contains(&root));
                drop(admission);
                let mut locks = std::mem::take(&mut source.physical_locks);
                locks.retain(|state| *state == root);
                assert_eq!(locks, [root]);
                let old_capacity = locks.capacity();
                let old_pointer = locks.as_ptr();
                let paid = *storage;
                let mut admission = ProbabilityKeyAdmission::new(&mut meter, storage, paid, cancel);
                reserve_capacity(&mut admission, &mut locks, old_capacity - 1).unwrap();
                assert!(matches!(
                    reserve_capacity(&mut admission, &mut locks, old_capacity),
                    Err(ProbabilityDocumentError::Limit {
                        limit: ProbabilityDocumentLimit::StorageBytes, bound, actual,
                    }) if bound == paid && actual == paid + u64::try_from(
                        old_capacity.saturating_mul(2).max(old_capacity + 1)
                            * std::mem::size_of::<ProbStateId>()
                    ).unwrap()
                ));
                drop(admission);
                assert_eq!(*storage, paid);
                assert_eq!(locks, [root]);
                assert_eq!(locks.capacity(), old_capacity);
                assert_eq!(locks.as_ptr(), old_pointer);
            },
        );
    }
}
