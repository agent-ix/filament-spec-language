// SPDX-License-Identifier: AGPL-3.0-or-later
#[cfg(test)]
mod worker_determinism_tests {
    use super::*;
    use crate::counter;
    use crate::counter::CounterStarts as _;
    use filament_semantic_value::checking::CheckMode;
    use fsl_replay_base::limits::model_check_limits::ModelCheckLimits;
    use fsl_replay_base::model_check::outcome::ModelCheckOutcome;
    use fsl_replay_base::result::terminal_data::ModelCheckLimit;
    use fsl_route::reductions::Reductions;
    use ix_trace_rs::trace;

    #[test]
    #[trace("TC-3245", "FR-126-AC-33", "FR-126-AC-35")]
    fn zero_spill_ceiling_is_refused_before_model_exploration() {
        let document = counter::document(false);
        let package = counter::package_with_mode(&document, counter::CONTRACT, CheckMode::Linked);
        let mut documents = crate::shared_world::ModelDocuments::new(document);
        let initial = vec![documents.start("initial", &[("a", 0), ("b", 0), ("c", 0), ("d", 0)])];
        let subject = counter::subject(
            &package,
            &documents,
            initial,
            &["a", "b", "c", "d"],
            counter::UNLIMITED,
        );

        let refusal = check_model(
            ModelCheckRequest {
                subject,
                workers: 1,
                temporal_clock_selections: &[],
                item: ModelCheckItem::DeadlockFreedom,
                max_depth: None,
                limits: ModelCheckLimits::default(),
                fingerprint: None,
                spill_memory_ceiling_bytes: Some(0),
                reductions: Reductions::default(),
                smt_encoding: Default::default(),
                smt_run: Default::default(),
            },
            &Cancel::new(),
        )
        .expect_err("zero cannot start an EN-1 run");

        assert!(matches!(refusal, ModelCheckRefusal::SpillMemoryCeiling));
    }

    fn retained_counter(
        ceiling: Option<u64>,
        fingerprint: Option<FingerprintOptions>,
        retained_bytes: u64,
        max_depth: Option<usize>,
    ) -> (Result<ModelCheckOutcome, ModelCheckRefusal>, u64) {
        let document = counter::document(false);
        let package = counter::package_with_mode(&document, counter::CONTRACT, CheckMode::Linked);
        let mut documents = crate::shared_world::ModelDocuments::new(document);
        let initial = vec![documents.start("initial", &[("a", 0)])];
        let subject = counter::subject(&package, &documents, initial, &["a"], counter::UNLIMITED);
        let cancel = Cancel::new();
        let mut engine_limits = fsl_replay_base::limits::EngineLimits::default();
        engine_limits.analysis_retained_bytes = retained_bytes;
        let retained = Budget::from_settings(
            &engine_limits,
            subject.simulation.limits.meter,
            &cancel,
        );
        let result = check_model_with_probe(
            ModelCheckRequest {
                subject,
                workers: 1,
                temporal_clock_selections: &[],
                item: ModelCheckItem::DeadlockFreedom,
                max_depth,
                limits: ModelCheckLimits::default(),
                fingerprint,
                spill_memory_ceiling_bytes: ceiling,
                reductions: Reductions::default(),
                smt_encoding: Default::default(),
                smt_run: Default::default(),
            },
            &cancel,
            false,
            &retained,
            #[cfg(feature = "engine-probe")]
            None,
            None,
        )
        .map(|run| run.outcome);
        (
            result,
            retained
                .consumed(Setting::AnalysisRetainedBytes)
                .expect("retained setting"),
        )
    }

    #[test]
    #[trace("FR-126-AC-34", "FR-255-AC-40", "TC-3245")]
    fn retained_store_grants_are_identical_when_spill_elides_copies() {
        let fingerprint = FingerprintOptions {
            bits: super::super::FingerprintBits::Bits64,
            seed: super::super::FingerprintSeed::from_hex(&"cd".repeat(32)).expect("fixed seed"),
        };
        for fingerprint in [None, Some(fingerprint)] {
            let (reference, paid) = retained_counter(None, fingerprint, 1_000_000, None);
            let reference = reference.expect("the counter check settles");
            assert!(matches!(reference, ModelCheckOutcome::Violated { .. }));
            let stats = reference.stats();
            assert!(stats.product_states > 1);
            assert!(paid > stats.product_states * EN1_STATE_OVERHEAD_BYTES);
            let mut short_prefix = None;
            for ceiling in [None, Some(1024)] {
                let (exact, exact_paid) = retained_counter(ceiling, fingerprint, paid, None);
                let exact = exact.expect("the exact logical allowance suffices");
                assert!(matches!(exact, ModelCheckOutcome::Violated { .. }));
                assert_eq!(exact.stats(), stats);
                assert_eq!(exact_paid, paid, "evicted and elided records remain paid");

                let (short, short_paid) = retained_counter(ceiling, fingerprint, paid - 1, None);
                let short = short.expect("a caller limit settles as a stop");
                assert_eq!(short.stats().product_states + 1, stats.product_states);
                assert!(matches!(short, ModelCheckOutcome::Stopped {
                    cause: IncompleteCause::ResourceExhausted,
                    limit: Some(ReachedLimit { limit: ModelCheckLimit::AnalysisRetainedBytes, value }),
                    ..
                } if value == paid - 1));
                assert!(short_paid < paid);
                assert!(short_paid >= (stats.product_states - 1) * EN1_STATE_OVERHEAD_BYTES);
                let prefix = (short.stats(), short_paid);
                assert_eq!(*short_prefix.get_or_insert(prefix), prefix);
            }
        }
    }

    #[test]
    #[trace("FR-126-AC-35", "FR-255-AC-40", "TC-3245")]
    fn spill_memory_refusal_is_distinct_from_retained_limit() {
        let (physical, paid) = retained_counter(Some(1), None, 1_000_000, None);
        assert!(matches!(
            physical.expect("typed stop"),
            ModelCheckOutcome::Stopped {
                cause: IncompleteCause::ResourceExhausted,
                limit: Some(ReachedLimit {
                    limit: ModelCheckLimit::SpillMemoryBytes,
                    value: 1
                }),
                ..
            }
        ));
        assert_eq!(paid, 0);
        let (logical, paid) = retained_counter(Some(1024), None, 1, None);
        assert!(matches!(
            logical.expect("typed stop"),
            ModelCheckOutcome::Stopped {
                cause: IncompleteCause::ResourceExhausted,
                limit: Some(ReachedLimit {
                    limit: ModelCheckLimit::AnalysisRetainedBytes,
                    value: 1
                }),
                ..
            }
        ));
        assert_eq!(paid, 0);
    }

    #[test]
    #[cfg(feature = "test-support")]
    #[trace("FR-126-AC-35", "FR-255-AC-40", "TC-3245")]
    fn paid_retention_survives_a_frontier_disk_failure() {
        let (root, root_paid) = retained_counter(None, None, 1_000_000, Some(0));
        assert_eq!(root.expect("initial-only check").stats().product_states, 1);
        observe_discoveries_for_test(Some(|_, _, _, _| {
            fsl_replay_base::model_check::spill::inject_failure_once("frontier", "write");
        }));
        let (failed, paid) = retained_counter(Some(1024), None, root_paid, None);
        observe_discoveries_for_test(None);
        assert!(
            matches!(failed, Err(ModelCheckRefusal::SpillStorage(ref error))
            if error.store == "frontier" && error.operation == "write")
        );
        assert_eq!(paid, root_paid);
        assert!(paid > 0);
    }

    #[test]
    #[trace("FR-126-AC-27", "FR-125-AC-16", "FR-940-AC-61")]
    fn the_instance_fold_moves_the_selected_runtime_with_its_outcome() {
        let document = counter::document(false);
        let package = counter::package_with_mode(&document, counter::CONTRACT, CheckMode::Linked);
        let mut documents = crate::shared_world::ModelDocuments::new(document);
        let initial = vec![documents.start("initial", &[("a", 0)])];
        let system = || {
            ModelSystem::new(
                counter::subject(
                    &package,
                    &documents,
                    initial.clone(),
                    &["a"],
                    counter::UNLIMITED,
                )
                .simulation,
            )
            .expect("actual admitted runtime")
        };
        for cancelled in [false, true] {
            let earlier = system();
            let kept = system();
            let earlier_owner = earlier.reference_normalized_models().as_ptr();
            let kept_owner = kept.reference_normalized_models().as_ptr();
            assert_ne!(
                earlier_owner, kept_owner,
                "independent actual admission owners"
            );
            let cause = if cancelled {
                IncompleteCause::Cancelled {
                    source: filament_exact::CancelCause::Requested,
                }
            } else {
                IncompleteCause::ResourceExhausted
            };
            let selected = combine_runs_with_earlier(
                ModelCheckRun {
                    outcome: ModelCheckOutcome::Stopped {
                        cause,
                        limit: None,
                        stats: Default::default(),
                    },
                    system: Some(earlier),
                },
                ModelCheckRun {
                    outcome: ModelCheckOutcome::BoundReached {
                        depth: 7,
                        stats: Default::default(),
                    },
                    system: Some(kept),
                },
            )
            .expect("the native fold settles");
            let selected_system = selected.system.expect("chosen original runtime");
            let selected_owner = selected_system.reference_normalized_models().as_ptr();
            assert_eq!(
                selected_owner,
                if cancelled { earlier_owner } else { kept_owner }
            );
            assert_eq!(
                matches!(selected.outcome, ModelCheckOutcome::Stopped { .. }),
                cancelled
            );
        }
    }

    #[test]
    #[trace("FR-126-AC-33", "TC-3244")]
    fn fingerprint_mode_reconstructs_exact_keys_for_found_violations() {
        let document = counter::document(false);
        let package = counter::package_with_mode(&document, counter::CONTRACT, CheckMode::Linked);
        let mut documents = crate::shared_world::ModelDocuments::new(document);
        let initial = vec![documents.start("initial", &[("a", 0)])];
        let subject = counter::subject(&package, &documents, initial, &["a"], counter::UNLIMITED);
        let fingerprint = FingerprintOptions {
            bits: super::super::FingerprintBits::Bits64,
            seed: super::super::FingerprintSeed::from_hex(&"cd".repeat(32))
                .expect("a valid fixed seed"),
        };

        let outcome = check_model(
            ModelCheckRequest {
                subject,
                workers: 1,
                temporal_clock_selections: &[],
                item: ModelCheckItem::DeadlockFreedom,
                max_depth: None,
                limits: ModelCheckLimits::default(),
                fingerprint: Some(fingerprint),
                spill_memory_ceiling_bytes: None,
                reductions: Reductions::default(),
                smt_encoding: Default::default(),
                smt_run: Default::default(),
            },
            &Cancel::new(),
        )
        .expect("the bounded counter model admits");
        let ModelCheckOutcome::Violated { counterexample, .. } = outcome else {
            panic!("the value-3 terminal state must be reported as a deadlock: {outcome:?}");
        };
        assert_eq!(counterexample.prefix.len(), 3);
        assert!(!counterexample.prefix[0].post_state.as_bytes().is_empty());
        assert!(!counterexample.prefix[2].post_state.as_bytes().is_empty());
    }

    /// FR-126-AC-27: a search of the earlier instances that stops on a limit
    /// keeps the later refutation; a cancelled one does not.
    #[trace("FR-126-AC-27", "FR-125-AC-16")]
    #[test]
    fn only_a_cancellation_of_the_earlier_search_discards_a_kept_refutation() {
        let stats = |product_states| fsl_replay_base::model_check::outcome::RunStats {
            product_states,
            ..Default::default()
        };
        let kept = || ModelCheckOutcome::BoundReached {
            depth: 7,
            stats: stats(1),
        };
        let stopped = |cause| ModelCheckOutcome::Stopped {
            cause,
            limit: None,
            stats: stats(2),
        };
        let limited = combine_with_earlier(stopped(IncompleteCause::ResourceExhausted), kept())
            .expect("combined");
        let ModelCheckOutcome::BoundReached {
            depth: 7,
            stats: total,
        } = limited
        else {
            panic!("the kept outcome, got {limited:?}");
        };
        assert_eq!(total.product_states, 3);
        let cause = IncompleteCause::Cancelled {
            source: filament_exact::CancelCause::Requested,
        };
        let cancelled = combine_with_earlier(stopped(cause), kept()).expect("combined");
        let ModelCheckOutcome::Stopped {
            cause: found,
            stats: total,
            ..
        } = cancelled
        else {
            panic!("the cancellation, got {cancelled:?}");
        };
        assert!(matches!(
            found,
            IncompleteCause::Cancelled {
                source: filament_exact::CancelCause::Requested,
            }
        ));
        assert_eq!(total.product_states, 3);
    }

    const MAKE: &str = "pre CanMake using v on M::Counter::make { self.value = 1 }\n\
                        post Make using v on M::Counter::make { self.value = 2 }\n";

    struct Evidence {
        outcome: Result<ModelCheckOutcome, ModelCheckRefusal>,
        frontier: Vec<Vec<u8>>,
        stopped_at_merge: Option<usize>,
        merged_states: Option<usize>,
    }

    fn hook(delay_first_job: bool, cancel_after_merged: Option<usize>) -> Arc<WorkerTestHook> {
        Arc::new(WorkerTestHook {
            delay_first_job,
            cancel_after_merged,
            cancelled: AtomicBool::new(false),
            active_workers: AtomicUsize::new(0),
            peak_workers: AtomicUsize::new(0),
            next_batch: AtomicUsize::new(0),
            completed: Mutex::new(BTreeMap::new()),
        })
    }

    fn run(
        workers: usize,
        max_candidates: u64,
        cancel_after_merged: Option<usize>,
        set_to: bool,
    ) -> Evidence {
        let mut document = counter::document(false);
        if set_to {
            let mut source: serde_json::Value =
                serde_json::from_slice(&document).expect("the counter source parses");
            let counter_type = source["types"]
                .as_array_mut()
                .expect("types")
                .iter_mut()
                .find(|declared| declared["identity"] == counter::key("Counter").node)
                .expect("Counter type");
            let operations = counter_type["operations"]
                .as_array_mut()
                .expect("operations");
            let mut make = operations[0].clone();
            make["identity"] = serde_json::json!(counter::key("Counter/make").node);
            make["name"] = serde_json::json!("make");
            operations.push(make);
            document = serde_json::to_vec(&source).expect("the fixture serializes");
        }
        let body = if set_to {
            format!("{}{MAKE}", counter::CONTRACT)
        } else {
            counter::CONTRACT.to_owned()
        };
        let package = counter::package_with_mode(&document, &body, CheckMode::Linked);
        let mut documents = crate::shared_world::ModelDocuments::new(document);
        let initial = vec![documents.start("initial", &[("a", 0), ("b", 0), ("c", 0), ("d", 0)])];
        let mut subject = counter::subject(
            &package,
            &documents,
            initial,
            &["a", "b", "c", "d"],
            counter::UNLIMITED,
        );
        subject.simulation.limits.expansion.max_candidates = max_candidates;
        let cancel = Cancel::new();
        let worker_hook = hook(workers > 1, cancel_after_merged);
        WORKER_TEST_HOOK.with(|slot| *slot.borrow_mut() = Some(Arc::clone(&worker_hook)));
        WORKER_TEST_FRONTIER.with(|frontier| frontier.borrow_mut().clear());
        WORKER_TEST_MERGE.set(None);
        WORKER_TEST_STOP_MERGE.set(None);
        let outcome = check_model(
            ModelCheckRequest {
                fingerprint: None,
                spill_memory_ceiling_bytes: None,
                subject,
                workers,
                temporal_clock_selections: &[],
                item: ModelCheckItem::DeadlockFreedom,
                max_depth: None,
                limits: ModelCheckLimits::default(),
                smt_encoding: Default::default(),
                smt_run: Default::default(),
                reductions: Reductions::default(),
            },
            &cancel,
        );
        WORKER_TEST_HOOK.with(|slot| {
            slot.borrow_mut().take();
        });
        let frontier = take_worker_test_frontier();
        let stopped_at_merge = take_worker_test_stop_merge();
        Evidence {
            outcome,
            frontier,
            stopped_at_merge,
            merged_states: WORKER_TEST_MERGE.with(Cell::get),
        }
    }

    fn stopped(outcome: &ModelCheckOutcome) -> (&IncompleteCause, Option<ReachedLimit>, RunStats) {
        match outcome {
            ModelCheckOutcome::Stopped {
                cause,
                limit,
                stats,
            } => (cause, *limit, *stats),
            other => panic!("expected a stopped run, got {other:?}"),
        }
    }

    fn completed_out_of_order(completions: &BTreeMap<usize, Vec<usize>>) -> bool {
        completions
            .values()
            .any(|batch| batch.len() > 1 && batch.first() != Some(&0) && batch.last() == Some(&0))
    }

    fn counter_frontier(states: &[Vec<u8>]) -> Vec<[i64; 4]> {
        states
            .iter()
            .map(|bytes| {
                let state: serde_json::Value =
                    serde_json::from_slice(bytes).expect("canonical state is JSON");
                let entries = state
                    .pointer("/semantic/entries/0/value/entries")
                    .and_then(serde_json::Value::as_array)
                    .expect("the counter population is in the semantic state");
                let mut values = [None; 4];
                for entry in entries {
                    let key = entry["key"]["identity"]
                        .as_str()
                        .expect("the state key has an object identity");
                    let index = match key {
                        "a" => 0,
                        "b" => 1,
                        "c" => 2,
                        "d" => 3,
                        other => panic!("unexpected counter key {other}"),
                    };
                    let value = entry["value"]["fields"][0]["value"]["value"]
                        .as_str()
                        .expect("the counter value is an integer")
                        .parse()
                        .expect("the counter value fits i64");
                    values[index] = Some(value);
                }
                values.map(|value| value.expect("all four counters remain present"))
            })
            .collect()
    }

    fn frontier_fingerprint(states: &[[i64; 4]]) -> u64 {
        let mut hash = 0xcbf29ce484222325_u64;
        for state in states {
            for value in state {
                for byte in value.to_le_bytes() {
                    hash = (hash ^ u64::from(byte)).wrapping_mul(0x100000001b3);
                }
            }
            hash = (hash ^ 0xff).wrapping_mul(0x100000001b3);
        }
        hash
    }

    /// FR-126-AC-20's raw worker outcomes can finish out of order, while the
    /// helper returns each expansion at its original frontier position.
    #[trace("TC-1417", "FR-126-AC-20")]
    #[test]
    fn a_later_worker_finishes_first_without_reordering_results() {
        let worker_hook = hook(true, None);
        WORKER_TEST_HOOK.with(|slot| *slot.borrow_mut() = Some(Arc::clone(&worker_hook)));
        let output = parallel_map(vec![0, 1, 2], 2, |position| *position);
        WORKER_TEST_HOOK.with(|slot| {
            slot.borrow_mut().take();
        });
        assert_eq!(output, [0, 1, 2]);
        assert!(completed_out_of_order(
            &worker_hook
                .completed
                .lock()
                .unwrap_or_else(std::sync::PoisonError::into_inner)
        ));
        assert_eq!(worker_hook.peak_workers.load(Ordering::Relaxed), 2);
    }

    /// FR-167-AC-8: a four-worker successor canonicalization batch occupies
    /// four workers, and its result slots retain input order.
    #[trace("FR-167-AC-8")]
    #[test]
    fn ordered_parallel_map_uses_each_requested_worker() {
        let active = Arc::new(AtomicUsize::new(0));
        let peak = Arc::new(AtomicUsize::new(0));
        let results = parallel_map((0..4).collect(), 4, {
            let active = Arc::clone(&active);
            let peak = Arc::clone(&peak);
            move |value| {
                let now = active.fetch_add(1, Ordering::Relaxed) + 1;
                peak.fetch_max(now, Ordering::Relaxed);
                std::thread::sleep(std::time::Duration::from_millis(20));
                active.fetch_sub(1, Ordering::Relaxed);
                value * 2
            }
        });
        assert_eq!(results, vec![0, 2, 4, 6]);
        assert_eq!(peak.load(Ordering::Relaxed), 4);
    }

    /// The bounded setTo domain contributes its first extra candidates when
    /// a Counter reaches value 2; the checked assertion is the seventh BFS
    /// expansion and its pending frontier is stable for all worker counts.
    #[trace("TC-1417", "FR-126-AC-20")]
    #[test]
    fn seventh_candidate_stop_has_the_same_frontier_for_every_worker_count() {
        for workers in [1, 2, 4, 64] {
            let evidence = run(workers, 1_200, None, true);
            let outcome = evidence.outcome.expect("the worker request is valid");
            let (cause, limit, stats) = stopped(&outcome);
            assert!(matches!(cause, IncompleteCause::ResourceExhausted));
            assert_eq!(
                limit,
                Some(ReachedLimit {
                    limit: ModelCheckLimit::MaxCandidates,
                    value: 1_200,
                })
            );
            assert_eq!(evidence.stopped_at_merge, Some(6));
            assert_eq!(
                stats,
                RunStats {
                    #[cfg(feature = "test-support")]
                    generated_model_initial_states: 1,
                    #[cfg(feature = "test-support")]
                    constructed_protocol_initial_states: 0,
                    product_states: 245,
                    product_edges: 1_920,
                    stutter_edges: 0,
                    automaton_states: 1,
                    depth: 2,
                    bound_limited: 0,
                    message_bound_limited: 0,
                    instance_limited: 0,
                }
            );
            let frontier = counter_frontier(&evidence.frontier);
            assert_eq!(frontier.len(), 239);
            assert_eq!(frontier.first(), Some(&[1, 0, 1, 1]));
            assert_eq!(frontier.last(), Some(&[3, 3, 2, 0]));
            assert_eq!(frontier_fingerprint(&frontier), 0xd911_fe24_9387_6e78);
        }
    }

    /// Cancellation after four coordinator-merged states has the same
    /// public stop and private frontier with one or four expansion workers.
    #[trace("TC-1417", "FR-126-AC-20")]
    #[test]
    fn cancellation_after_four_merges_keeps_the_same_frontier() {
        let sequential = run(1, 1_000_000, Some(4), false);
        let parallel = run(4, 1_000_000, Some(4), false);
        let sequential_outcome = sequential
            .outcome
            .expect("the single-worker request is valid");
        let parallel_outcome = parallel.outcome.expect("the four-worker request is valid");
        let sequential_stop = stopped(&sequential_outcome);
        let parallel_stop = stopped(&parallel_outcome);
        let sequential_frontier = counter_frontier(&sequential.frontier);
        assert!(matches!(
            sequential_stop.0,
            IncompleteCause::Cancelled {
                source: filament_exact::CancelCause::Requested,
            }
        ));
        assert_eq!(sequential_stop.1, None);
        assert_eq!(
            sequential_stop.2,
            RunStats {
                #[cfg(feature = "test-support")]
                generated_model_initial_states: 1,
                #[cfg(feature = "test-support")]
                constructed_protocol_initial_states: 0,
                product_states: 239,
                product_edges: 1_024,
                stutter_edges: 0,
                automaton_states: 1,
                depth: 2,
                bound_limited: 0,
                message_bound_limited: 0,
                instance_limited: 0,
            }
        );
        assert!(matches!(
            parallel_stop.0,
            IncompleteCause::Cancelled {
                source: filament_exact::CancelCause::Requested,
            }
        ));
        assert_eq!(parallel_stop.1, sequential_stop.1);
        assert_eq!(parallel_stop.2, sequential_stop.2);
        assert_eq!(sequential.frontier, parallel.frontier);
        assert_eq!(sequential.merged_states, Some(4));
        assert_eq!(parallel.merged_states, Some(4));
        assert_eq!(sequential_frontier.len(), 235);
        assert_eq!(sequential_frontier.first(), Some(&[1, 0, 0, 3]));
        assert_eq!(sequential_frontier.last(), Some(&[3, 3, 3, 3]));
        assert_eq!(
            frontier_fingerprint(&sequential_frontier),
            0x4af4_e346_6be5_c4e7
        );
    }
}

#[cfg(test)]
mod atom_reading_cache_tests {
    use super::{retain_atom_reading, AtomReadingCacheStop, AtomReadings, StateKey};
    use filament_exact::{Cancel, ScalarLimits};
    use fsl_eval::temporal::AtomReading;
    use fsl_foundation::budget::{Budget, BudgetStop};
    use fsl_foundation::{Setting, SettingLimits};
    use ix_trace_rs::trace;

    struct RetainedLimit(u64);

    impl SettingLimits for RetainedLimit {
        fn bounds(&self) -> Vec<(Setting, u64)> {
            vec![(Setting::AnalysisRetainedBytes, self.0)]
        }

        fn set_bound(&mut self, setting: Setting, bound: u64) -> bool {
            if setting == Setting::AnalysisRetainedBytes {
                self.0 = bound;
                true
            } else {
                false
            }
        }
    }

    #[test]
    #[trace("FR-255-AC-40")]
    fn denied_atom_reading_charge_leaves_the_cache_empty() {
        let cancel = Cancel::new();
        let budget = Budget::from_settings(
            &RetainedLimit(0),
            ScalarLimits {
                integer_bits: u64::MAX,
                decimal_digits: u64::MAX,
                scale_expansion: u64::MAX,
                text_input_bytes: u64::MAX,
                text_scalars: u64::MAX,
                normalized_scalars: u64::MAX,
                unit_edges: u64::MAX,
                value_occurrences: u64::MAX,
                work_units: u64::MAX,
                result_units: u64::MAX,
                projection_bytes: u64::MAX,
            },
            &cancel,
        );
        let state_key = StateKey::from_canonical_bytes(b"model-state".to_vec());
        let mut readings = AtomReadings::new();

        let result = retain_atom_reading(
            &mut readings,
            &budget,
            state_key.as_bytes(),
            0,
            0,
            1,
            AtomReading::True,
        );

        assert!(matches!(
            result,
            Err(AtomReadingCacheStop::Budget(BudgetStop::Limit(limit)))
                if limit.setting() == Setting::AnalysisRetainedBytes
        ));
        assert!(readings.is_empty());
        assert_eq!(budget.consumed(Setting::AnalysisRetainedBytes), Some(0));
    }
}

#[cfg(test)]
mod prepare_stop_tests {
    use super::*;

    /// QSL-4271 FND-007: a cancel or work stop of a TP-4 instance translation
    /// settles as the run's own stop, like `prepare`'s. No owning AC.
    #[test]
    fn an_instance_translation_stop_settles_as_the_runs_stop() {
        let cancelled = ModelCheckRefusal::Item(ItemRefusal::Automaton(AutomatonError::Cancelled(
            filament_exact::CancelCause::Requested,
        )));
        assert!(matches!(
            prepare_stop::<ModelTransition>(cancelled),
            Ok(ModelCheckOutcome::Stopped {
                cause: IncompleteCause::Cancelled { .. },
                ..
            })
        ));
        let work = ModelCheckRefusal::Item(ItemRefusal::Automaton(AutomatonError::Work {
            limit_kind: filament_exact::LimitKind::WorkUnits,
            limit: 3,
        }));
        assert!(matches!(
            prepare_stop::<ModelTransition>(work),
            Ok(ModelCheckOutcome::Stopped {
                cause: IncompleteCause::ResourceExhausted,
                ..
            })
        ));
    }
}
