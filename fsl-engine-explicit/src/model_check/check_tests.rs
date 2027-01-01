// SPDX-License-Identifier: AGPL-3.0-or-later
#[cfg(test)]
mod worker_determinism_tests {
    use super::*;
    use crate::counter;
    use crate::counter::CounterStarts as _;
    use filament_semantic_value::checking::CheckMode;
    use fsl_eval::simulation::test_route::with_ctx;
    use fsl_foundation::stop_record::{StopCause, StopRecord};
    use fsl_replay_base::limits::model_check_limits::ModelCheckLimits;
    use fsl_replay_base::model_check::item::InvariantClause;
    use fsl_replay_base::model_check::outcome::ModelCheckOutcome;
    use fsl_replay_base::result::terminal_data::ModelCheckLimit;
    use fsl_route::reductions::Reductions;
    use ix_trace_rs::trace;
    use std::sync::{Mutex, OnceLock};

    thread_local! {
        static REMOVED_SCRATCH_DIRECTORIES: std::cell::RefCell<Vec<&'static str>> = const {
            std::cell::RefCell::new(Vec::new())
        };
    }

    fn observe_scratch_removal(store: &'static str, path: &std::path::Path) {
        assert!(!path.exists(), "Scratch::remove has removed its private directory");
        REMOVED_SCRATCH_DIRECTORIES.with(|removed| removed.borrow_mut().push(store));
    }

    struct ScratchRemovalObserver;

    impl ScratchRemovalObserver {
        fn start() -> Self {
            REMOVED_SCRATCH_DIRECTORIES.with(|removed| removed.borrow_mut().clear());
            fsl_replay_base::model_check::spill::observe_scratch_removals_for_test(Some(
                observe_scratch_removal,
            ));
            Self
        }
    }

    impl Drop for ScratchRemovalObserver {
        fn drop(&mut self) {
            fsl_replay_base::model_check::spill::observe_scratch_removals_for_test(None);
        }
    }

    static EN1_RESIDENT_CHECKPOINTS: OnceLock<
        Mutex<Vec<(usize, usize, usize, usize, usize, Option<u64>, Option<u64>)>>,
    > = OnceLock::new();

    fn read_rss_kib(field: &str) -> Option<u64> {
        let status = std::fs::read_to_string("/proc/self/status").ok()?;
        status.lines().find_map(|line| {
            let rest = line.strip_prefix(field)?;
            rest.split_whitespace().next()?.parse().ok()
        })
    }

    fn observe_en1_resident_checkpoint(
        states: usize,
        index_capacity: usize,
        store_bytes: usize,
        predecessor_record_bytes: usize,
        nodes_capacity: usize,
    ) {
        if !matches!(states, 32_768 | 65_536 | 100_000 | 524_288 | 524_289) {
            return;
        }
        let rss_kib = read_rss_kib("VmRSS:");
        let peak_rss_kib = read_rss_kib("VmHWM:");
        eprintln!(
            "QSL-5117 EN1 resident states={states} index_capacity={index_capacity} store_bytes={store_bytes} predecessor_record_bytes={predecessor_record_bytes} nodes_capacity={nodes_capacity} rss_kib={rss_kib:?} peak_rss_kib={peak_rss_kib:?}"
        );
        EN1_RESIDENT_CHECKPOINTS
            .get_or_init(|| Mutex::new(Vec::new()))
            .lock()
            .unwrap_or_else(std::sync::PoisonError::into_inner)
            .push((
                states,
                index_capacity,
                store_bytes,
                predecessor_record_bytes,
                nodes_capacity,
                rss_kib,
                peak_rss_kib,
            ));
    }

    fn cancellation_stop() -> StopRecord {
        StopRecord {
            cause: StopCause::Cancelled,
            setting: None,
            bound: None,
            needed: None,
            location: None,
            call_stack: Vec::new(),
            position: None,
            steps: None,
        }
    }

    #[test]
    #[trace("TC-1161", "TC-1169", "FR-255-AC-83", "FR-1070-AC-14")]
    fn native_resident_limits_deny_adjacent_capacity_in_declaration_order() {
        use fsl_foundation::native_execution_limits::{NativeExecutionLimit, NativeExecutionLimitsV1};
        use fsl_foundation::stop_record::StopUnit;
        use fsl_foundation::SettingLimits;

        let document = counter::document(false);
        let source = "pre CanInc using v on M::Counter::inc { self.value < 1 }\n\
                      post Inc using v on M::Counter::inc { self.value - pre(self.value) = 1 }\n\
                      invariant Nonnegative using v on M::Counter at current { self.value >= 0 }";
        let package = counter::package_with_mode(&document, source, CheckMode::Linked);
        let invariant = &package.checked().state_clauses()[0];
        let mut documents = crate::shared_world::ModelDocuments::new(document);
        let initial = documents.start("initial", &[("a", 0)]);
        let run = |native_execution_limits| {
            with_ctx(|ctx| {
                let request = ModelCheckRequest {
                    native_execution_limits,
                    subject: counter::subject(&package, &documents, vec![initial.clone()], &["a"]),
                    workers: 1,
                    temporal_clock_selections: &[],
                    item: ModelCheckItem::Invariant {
                        clause: InvariantClause::of(invariant),
                    },
                    max_depth: None,
                    limits: ModelCheckLimits::default(),
                    fingerprint: None,
                    spill_memory_ceiling_bytes: None,
                    reductions: Reductions::default(),
                    smt_encoding: Default::default(),
                    smt_run: Default::default(),
                };
                check_model_with_probe(
                    request,
                    false,
                    EvidenceMode::Off,
                    &published_budget(ctx),
                    None,
                    NativePreparationLimits::default(),
                    #[cfg(feature = "engine-probe")]
                    None,
                    None,
                    &mut None,
                    ctx,
                )
                .unwrap()
                .outcome
            })
        };
        assert!(matches!(run(NativeExecutionLimitsV1::default()), ModelCheckOutcome::HoldsUnchecked { .. }));
        for resource in NativeExecutionLimit::ALL {
            let setting = resource.setting();
            let mut capacities = NativeExecutionLimitsV1::default();
            let mut bound = 0;
            let mut last_denied = None;
            loop {
                assert!(capacities.set_bound(setting, bound));
                match run(capacities) {
                    ModelCheckOutcome::Stopped { stop, .. } => {
                        assert_eq!(stop.setting, Some(setting.name()));
                        assert_eq!(stop.bound, Some(bound));
                        assert_eq!(stop.position, None);
                        let needed = stop.needed.expect("resident denial has a needed capacity");
                        let (cause, unit) = match resource {
                            NativeExecutionLimit::CandidateTileRows
                            | NativeExecutionLimit::StagedOutputSlots
                            | NativeExecutionLimit::ParentTaskDescriptors => (StopCause::SearchLimit, StopUnit::Count),
                            _ => (StopCause::StorageLimit, StopUnit::Bytes),
                        };
                        assert_eq!((stop.cause, needed.unit), (cause, unit));
                        let filament_exact::Needed::Exact(next) = needed.amount else {
                            panic!("the finite fixture has an exact demand");
                        };
                        assert!(next > bound, "{setting}");
                        bound = next;
                        last_denied = Some(stop);
                    }
                    ModelCheckOutcome::HoldsUnchecked { .. } => break,
                    other => panic!("unexpected result for {setting}: {other:?}"),
                }
            }
            let mut expected = last_denied.expect("each fixture resource has nonzero demand");
            assert!(capacities.set_bound(setting, bound - 1));
            expected.bound = Some(bound - 1);
            let ModelCheckOutcome::Stopped { stop, .. } = run(capacities) else {
                panic!("{setting} must deny one unit below the minimum");
            };
            assert_eq!(stop, expected);
        }
    }

    #[test]
    #[trace("TC-3245", "FR-126-AC-33", "FR-126-AC-35")]
    fn zero_spill_ceiling_is_refused_before_model_exploration() {
        let document = counter::document(false);
        let package = counter::package_with_mode(&document, counter::CONTRACT, CheckMode::Linked);
        let mut documents = crate::shared_world::ModelDocuments::new(document);
        let initial = vec![documents.start("initial", &[("a", 0), ("b", 0), ("c", 0), ("d", 0)])];
        let subject = counter::subject(&package, &documents, initial, &["a", "b", "c", "d"]);

        let refusal = with_ctx(|ctx| {
            check_model(
                ModelCheckRequest {
                    native_execution_limits: Default::default(),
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
                ctx,
            )
        })
        .expect_err("zero cannot start an EN-1 run");

        assert!(matches!(refusal, ModelCheckRefusal::SpillMemoryCeiling));
    }

    #[test]
    #[ignore = "integrated EN-1 resident measurement at 524,289 retained states"]
    #[trace("FR-1097-AC-8", "FR-1097-AC-11", "FR-126-AC-35")]
    fn integrated_en1_store_resident_measurement() {
        // One counter gives a 524,290-state chain. The configured state limit
        // stops the real ProductSearch after retaining its first 524,289 keys.
        const MAX: u64 = 524_289;
        const KEYS: [&str; 1] = ["a"];
        let mut document: serde_json::Value =
            serde_json::from_slice(&counter::document(false)).expect("the counter document parses");
        let level = document["types"]
            .as_array_mut()
            .expect("counter types are an array")
            .iter_mut()
            .find(|ty| ty["identity"] == counter::key("Level").node)
            .expect("the counter level declaration exists");
        let maximum = level["constraints"]
            .as_array_mut()
            .expect("level constraints are an array")
            .iter_mut()
            .find(|constraint| constraint["keyword"] == "max")
            .expect("the level maximum exists");
        maximum["operands"]["value"] = serde_json::Value::String(MAX.to_string());
        let document = serde_json::to_vec(&document).expect("the widened counter document encodes");
        let source = format!(
            "pre CanInc using v on M::Counter::inc {{ self.value < {MAX} }}\n\
             post Inc using v on M::Counter::inc {{ self.value - pre(self.value) = 1 }}\n\
             invariant Nonnegative using v on M::Counter at current {{ self.value >= 0 }}\n"
        );
        let package = counter::package_with_mode(&document, &source, CheckMode::Linked);
        let invariant = package
            .checked()
            .state_clauses()
            .iter()
            .find(|clause| clause.name() == "Nonnegative")
            .expect("the measurement request has a nonrefuting invariant");
        let mut documents = crate::shared_world::ModelDocuments::new(document);
        let objects = KEYS.iter().map(|key| (*key, 0)).collect::<Vec<_>>();
        let initial = vec![documents.start("initial", &objects)];
        let subject = counter::subject(&package, &documents, initial, &KEYS);
        let mut limits = ModelCheckLimits::default();
        limits.limits.max_states = 524_289;
        limits.limits.max_transitions = 10_000_000;
        EN1_RESIDENT_CHECKPOINTS
            .get_or_init(|| Mutex::new(Vec::new()))
            .lock()
            .unwrap_or_else(std::sync::PoisonError::into_inner)
            .clear();
        observe_store_measurements_for_test(Some((524_289, observe_en1_resident_checkpoint)));
        let bounds = filament_exact::Bounds::new(
            filament_exact::ValueLimits {
                integer_bits: u64::MAX,
                decimal_digits: u64::MAX,
                scale_expansion: u64::MAX,
                text_input_bytes: u64::MAX,
                text_scalars: u64::MAX,
                normalized_scalars: u64::MAX,
                unit_edges: u64::MAX,
                value_occurrences: u64::MAX,
            },
            filament_exact::Cancel::new(),
        );
        let mut ctx = fsl_eval::context::EvalContext::route_root(
            &bounds,
            filament_eval::StorageLimits {
                pending_bytes: 1 << 30,
                builder_bytes: 1 << 30,
            },
            fsl_eval::context::ROUTE_STORAGE_SETTINGS,
        );
        let outcome = check_model(
            ModelCheckRequest {
                native_execution_limits: Default::default(),
                subject,
                workers: 1,
                temporal_clock_selections: &[],
                item: ModelCheckItem::Invariant {
                    clause: InvariantClause::of(invariant),
                },
                max_depth: None,
                limits,
                fingerprint: None,
                spill_memory_ceiling_bytes: None,
                reductions: Reductions::default(),
                smt_encoding: Default::default(),
                smt_run: Default::default(),
            },
            &mut ctx,
        );
        observe_store_measurements_for_test(None);
        let outcome = outcome.expect("the integrated EN-1 request reaches the state bound");
        let ModelCheckOutcome::Stopped { stop, .. } = outcome else {
            panic!("the ordinary ProductSearch route must stop at its state bound: {outcome:?}");
        };
        assert_eq!(stop.setting, Some("model_check.max_states"));
        assert_eq!(stop.bound, Some(524_289));
        assert_eq!(stop.needed, None);
        let checkpoints = EN1_RESIDENT_CHECKPOINTS
            .get_or_init(|| Mutex::new(Vec::new()))
            .lock()
            .unwrap_or_else(std::sync::PoisonError::into_inner);
        for expected in [32_768, 65_536, 100_000, 524_288, 524_289] {
            assert!(
                checkpoints
                    .iter()
                    .any(|checkpoint| checkpoint.0 == expected),
                "the request must retain checkpoint {expected}: {checkpoints:?}"
            );
        }
        for checkpoint in checkpoints.iter() {
            assert!(checkpoint.1 > 0, "the exact key index is live");
            assert!(checkpoint.2 > 0, "the exact store arrays are live");
            assert!(checkpoint.3 > 0, "predecessor records are live");
            assert!(checkpoint.4 >= checkpoint.0, "EN-1 nodes remain retained");
        }
    }

    #[test]
    #[trace("FR-1097-AC-8", "FR-126-AC-34", "FR-126-AC-35")]
    fn checked_large_spill_proof_reads_back_certificate_and_cleans_store() {
        const MAX: u64 = 4_095;
        let mut document: serde_json::Value =
            serde_json::from_slice(&counter::document(false)).expect("the counter document parses");
        let level = document["types"]
            .as_array_mut()
            .expect("counter types are an array")
            .iter_mut()
            .find(|ty| ty["identity"] == counter::key("Level").node)
            .expect("the counter level declaration exists");
        let maximum = level["constraints"]
            .as_array_mut()
            .expect("level constraints are an array")
            .iter_mut()
            .find(|constraint| constraint["keyword"] == "max")
            .expect("the level maximum exists");
        maximum["operands"]["value"] = serde_json::Value::String(MAX.to_string());
        let document = serde_json::to_vec(&document).expect("the widened counter document encodes");
        let source = format!(
            "pre CanInc using v on M::Counter::inc {{ self.value < {MAX} }}\n\
             post Inc using v on M::Counter::inc {{ self.value - pre(self.value) = 1 }}\n\
             invariant Nonnegative using v on M::Counter at current {{ self.value >= 0 }}\n"
        );
        let package = counter::package_with_mode(&document, &source, CheckMode::Linked);
        let invariant = package
            .checked()
            .state_clauses()
            .iter()
            .find(|clause| clause.name() == "Nonnegative")
            .expect("the checked request has a nonrefuting invariant");
        let mut documents = crate::shared_world::ModelDocuments::new(document);
        let initial = vec![documents.start("initial", &[("a", 0)])];
        let subject = counter::subject(&package, &documents, initial, &["a"]);
        let item = ModelCheckItem::Invariant {
            clause: InvariantClause::of(invariant),
        };
        let mut limits = ModelCheckLimits::default();
        limits.limits.max_states = 4_097;
        limits.limits.max_transitions = 10_000;
        let certificate_request = ModelCheckRequest::certificate_request_over(
            checked_subject,
            &subject,
            &[],
            &item,
            None,
            Default::default(),
        )
        .expect("the ordinary invariant request has a certificate form");
        let cleanup_observer = ScratchRemovalObserver::start();

        // The separate SeenSet control exercises 4,096 retained 1 KiB keys;
        // this control drives the same file-backed range store through EN-1's
        // checked certificate producer and the independent replay checker.
        let (stats, checked) = with_ctx(|ctx| {
            let outcome = check_model(
                ModelCheckRequest {
                    native_execution_limits: Default::default(),
                    subject,
                    workers: 1,
                    temporal_clock_selections: &[],
                    item,
                    max_depth: None,
                    limits: limits.clone(),
                    fingerprint: None,
                    spill_memory_ceiling_bytes: Some(1_048_576),
                    reductions: Reductions::default(),
                    smt_encoding: Default::default(),
                    smt_run: Default::default(),
                },
                ctx,
            )
            .expect("the checked spill-backed product and certificate are admitted");
            let (certificate, stats) = match outcome {
                ModelCheckOutcome::Holds {
                    certificate,
                    stats,
                } => (certificate, stats),
                other => panic!(
                    "the checked counter chain must prove; got outcome {:?}",
                    std::mem::discriminant(&other)
                ),
            };
            let fsl_replay_base::proof_result::proof_certificate::ProofCertificate::Closure(
                closure,
            ) = certificate
            else {
                panic!("the invariant proof carries a closure certificate");
            };
            assert_eq!(closure.states.len(), 4_096);
            let checked = fsl_replay_certificate_check::certificate::closure::check_closure(
                &certificate_request,
                &closure,
                &limits,
                ctx,
            )
            .expect("the independent checker reads back the spilled proof");
            (stats, checked)
        });
        drop(cleanup_observer);
        assert_eq!(stats.product_states, 4_096);
        REMOVED_SCRATCH_DIRECTORIES.with(|removed| {
            let removed = removed.borrow();
            assert!(
                removed.iter().filter(|store| **store == "seen-set").count() >= 2,
                "check_model removes both the root index and product seen-set scratch stores"
            );
        });
        assert!(matches!(
            checked,
            fsl_replay_base::certificate::closure::vocabulary::TemporalCertificateCheck::Accepted
        ));
    }

    fn checked_subject<'a>(
        subject: &fsl_eval::model_subject::ModelSubject<'a>,
    ) -> Option<fsl_replay_base::certificate::subject::vocabulary::CheckedSubject<'a>> {
        // This counter fixture has no temporal proof bounds.
        fsl_replay_certificate_check::certificate::subject::checked_subject(
            &subject.simulation,
            Vec::new(),
        )
    }

    #[test]
    #[trace("FR-127-AC-23")]
    fn general_route_class_matches_the_ordinary_completed_search() {
        let document = counter::document(false);
        let package = counter::package_with_mode(
            &document,
            &format!(
                "{0}invariant Safe using v on M::Counter at current {{ self.value >= 0 }}\n",
                counter::CONTRACT
            ),
            CheckMode::Linked,
        );
        let mut documents = crate::shared_world::ModelDocuments::new(document);
        let initial = vec![documents.start("initial", &[("a", 0)])];
        let request = || ModelCheckRequest {
            native_execution_limits: Default::default(),
            subject: counter::subject(&package, &documents, initial.clone(), &["a"]),
            workers: 1,
            temporal_clock_selections: &[],
            item: ModelCheckItem::DeadlockFreedom,
            max_depth: None,
            limits: ModelCheckLimits::default(),
            fingerprint: None,
            spill_memory_ceiling_bytes: None,
            reductions: Reductions::default(),
            smt_encoding: Default::default(),
            smt_run: Default::default(),
        };
        let ordinary = with_ctx(|ctx| {
            let retained = published_budget(ctx);
            let mut accounting = fsl_replay_base::outcome::accounting::ItemAccounting::new(
                fsl_foundation::RequestIndex::new(0),
                fsl_replay_base::outcome::accounting::AccountingSettlement::Result,
            );
            check_model_with_stutter_closure_with_accounting(
                request(),
                false,
                fsl_foundation::evidence::EvidenceMode::Off,
                &retained,
                None,
                &mut accounting,
                ctx,
            )
        })
        .expect("ordinary general exploration completes");
        let (routed, execution_class) = with_ctx(|ctx| {
            let retained = published_budget(ctx);
            let mut accounting = fsl_replay_base::outcome::accounting::ItemAccounting::new(
                fsl_foundation::RequestIndex::new(0),
                fsl_replay_base::outcome::accounting::AccountingSettlement::Result,
            );
            let mut execution_class = None;
            let result = check_model_with_stutter_closure_with_accounting_and_route(
                request(),
                false,
                fsl_foundation::evidence::EvidenceMode::Off,
                &retained,
                None,
                &mut accounting,
                &mut execution_class,
                ctx,
            );
            (result, execution_class)
        });
        let routed = routed.expect("route-observed general exploration completes");
        assert_eq!(format!("{:?}", routed.outcome), format!("{ordinary:?}"));
        assert_eq!(
            execution_class,
            Some(fsl_engine_kernel::model_check::runtime_contract::ExecutedRouteClass::General)
        );
    }

    #[test]
    #[trace("FR-127-AC-1")]
    fn unchecked_counter_preserves_the_native_deadlock() {
        use fsl_foundation::evidence::EvidenceMode;

        let document = counter::document(false);
        let package = counter::package_with_mode(&document, counter::CONTRACT, CheckMode::Linked);
        let mut documents = crate::shared_world::ModelDocuments::new(document);
        let initial = vec![documents.start("initial", &[("a", 0)])];
        let run = |evidence| {
            with_ctx(|ctx| {
                let retained = published_budget(ctx);
                check_model_with_probe(
                    ModelCheckRequest {
                        native_execution_limits: Default::default(),
                        subject: counter::subject(&package, &documents, initial.clone(), &["a"]),
                        workers: 1,
                        temporal_clock_selections: &[],
                        item: ModelCheckItem::DeadlockFreedom,
                        max_depth: None,
                        limits: ModelCheckLimits::default(),
                        fingerprint: None,
                        spill_memory_ceiling_bytes: None,
                        reductions: Reductions::default(),
                        smt_encoding: Default::default(),
                        smt_run: Default::default(),
                    },
                    false,
                    evidence,
                    &retained,
                    None,
                    super::NativePreparationLimits::default(),
                    #[cfg(feature = "engine-probe")]
                    None,
                    None,
                    &mut None,
                    ctx,
                )
                .unwrap()
                .outcome
            })
        };
        let checked = run(EvidenceMode::Checked);
        let unchecked = run(EvidenceMode::Off);
        let ModelCheckOutcome::Violated { counterexample, .. } = checked else {
            panic!("the checked run finds a deadlock");
        };
        let ModelCheckOutcome::ViolatedUnchecked {
            counterexample: finding,
            ..
        } = unchecked
        else {
            panic!("the unchecked run returns its concrete native counterexample");
        };
        assert_eq!(finding.kind, CounterexampleKind::Deadlock);
        assert_eq!(finding, counterexample);
    }

    #[test]
    #[trace("FR-126-AC-27", "FR-125-AC-16", "FR-940-AC-61")]
    fn the_instance_fold_moves_the_selected_runtime_with_its_outcome() {
        let document = counter::document(false);
        let package = counter::package_with_mode(&document, counter::CONTRACT, CheckMode::Linked);
        let mut documents = crate::shared_world::ModelDocuments::new(document);
        let initial = vec![documents.start("initial", &[("a", 0)])];
        let system = || {
            with_ctx(|ctx| {
                ModelSystem::new(
                    counter::subject(&package, &documents, initial.clone(), &["a"]).simulation,
                    ctx,
                )
                .expect("actual admitted runtime")
            })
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
            let stop = if cancelled {
                cancellation_stop()
            } else {
                ModelCheckLimit::MaxStates.stop_record(2, None)
            };
            let selected = combine_runs_with_earlier(
                ModelCheckRun {
                    outcome: ModelCheckOutcome::Stopped {
                        stop,
                        stats: Default::default(),
                    },
                    system: Some(earlier),
                    binding: None,
                    execution_class: None,
                },
                ModelCheckRun {
                    outcome: ModelCheckOutcome::BoundReached {
                        depth: 7,
                        stats: Default::default(),
                    },
                    system: Some(kept),
                    binding: None,
                    execution_class: None,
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
        let subject = counter::subject(&package, &documents, initial, &["a"]);
        let fingerprint = FingerprintOptions {
            bits: super::super::FingerprintBits::Bits64,
            seed: super::super::FingerprintSeed::from_hex(&"cd".repeat(32))
                .expect("a valid fixed seed"),
        };

        let outcome = with_ctx(|ctx| {
            check_model(
                ModelCheckRequest {
                    native_execution_limits: Default::default(),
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
                ctx,
            )
        })
        .expect("the bounded counter model admits");
        let ModelCheckOutcome::Violated { counterexample, .. } = outcome else {
            panic!("the value-3 terminal state must be reported as a deadlock: {outcome:?}");
        };
        assert_eq!(counterexample.prefix.len(), 3);
        assert!(!counterexample.prefix[0].post_state.as_bytes().is_empty());
        assert!(!counterexample.prefix[2].post_state.as_bytes().is_empty());
    }

    #[test]
    #[trace("FR-126-AC-33", "FR-126-AC-35", "FR-1097-AC-8")]
    fn spill_product_store_reconstructs_first_predecessor_witness() {
        let document = counter::document(false);
        let package = counter::package_with_mode(&document, counter::CONTRACT, CheckMode::Linked);
        let mut documents = crate::shared_world::ModelDocuments::new(document);
        let initial = vec![documents.start("initial", &[("a", 0)])];
        let subject = counter::subject(&package, &documents, initial, &["a"]);

        let outcome = with_ctx(|ctx| {
            check_model(
                ModelCheckRequest {
                    native_execution_limits: Default::default(),
                    subject,
                    workers: 1,
                    temporal_clock_selections: &[],
                    item: ModelCheckItem::DeadlockFreedom,
                    max_depth: None,
                    limits: ModelCheckLimits::default(),
                    fingerprint: None,
                    spill_memory_ceiling_bytes: Some(1_048_576),
                    reductions: Reductions::default(),
                    smt_encoding: Default::default(),
                    smt_run: Default::default(),
                },
                ctx,
            )
        })
        .expect("the spill-backed exact product store admits the counter model");
        let ModelCheckOutcome::Violated { counterexample, .. } = outcome else {
            panic!("the terminal state remains a reported deadlock: {outcome:?}");
        };
        assert_eq!(counterexample.prefix.len(), 3);
        assert!(counterexample
            .prefix
            .iter()
            .all(|step| !step.post_state.as_bytes().is_empty()));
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
        let stopped = |stop| ModelCheckOutcome::Stopped {
            stop,
            stats: stats(2),
        };
        let limited = combine_with_earlier(
            stopped(ModelCheckLimit::MaxStates.stop_record(2, None)),
            kept(),
        )
        .expect("combined");
        let ModelCheckOutcome::BoundReached {
            depth: 7,
            stats: total,
        } = limited
        else {
            panic!("the kept outcome, got {limited:?}");
        };
        assert_eq!(total.product_states, 3);
        let cancelled =
            combine_with_earlier(stopped(cancellation_stop()), kept()).expect("combined");
        let ModelCheckOutcome::Stopped {
            stop: found,
            stats: total,
            ..
        } = cancelled
        else {
            panic!("the cancellation, got {cancelled:?}");
        };
        assert_eq!(found.cause, StopCause::Cancelled);
        assert_eq!(total.product_states, 3);
    }

    const MAKE: &str = "pre CanMake using v on M::Counter::make { self.value = 1 }\n\
                        post Make using v on M::Counter::make { self.value = 2 }\n";

    fn hook(delay_first_job: bool) -> Arc<WorkerTestHook> {
        Arc::new(WorkerTestHook {
            delay_first_job,
            active_workers: AtomicUsize::new(0),
            peak_workers: AtomicUsize::new(0),
            next_batch: AtomicUsize::new(0),
            completed: Mutex::new(BTreeMap::new()),
        })
    }

    fn run(
        workers: usize,
        max_candidates: u64,
        cancel_before_search: bool,
    ) -> Result<ModelCheckOutcome, ModelCheckRefusal> {
        let mut document = counter::document(false);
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
        let body = format!("{}{MAKE}", counter::CONTRACT);
        let package = counter::package_with_mode(&document, &body, CheckMode::Linked);
        let mut documents = crate::shared_world::ModelDocuments::new(document);
        let initial = vec![documents.start("initial", &[("a", 0), ("b", 0), ("c", 0), ("d", 0)])];
        let mut subject = counter::subject(&package, &documents, initial, &["a", "b", "c", "d"]);
        subject.simulation.limits.expansion.max_candidates = max_candidates;
        let outcome = with_ctx(|ctx| {
            if cancel_before_search {
                ctx.bounds()
                    .cancel()
                    .cancel(filament_exact::CancelCause::Requested);
            }
            check_model(
                ModelCheckRequest {
                    native_execution_limits: Default::default(),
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
                ctx,
            )
        });
        outcome
    }

    fn stopped(
        outcome: &ModelCheckOutcome,
    ) -> (&fsl_foundation::stop_record::StopRecord, RunStats) {
        match outcome {
            ModelCheckOutcome::Stopped { stop, stats } => (stop, *stats),
            other => panic!("expected a stopped run, got {other:?}"),
        }
    }

    fn completed_out_of_order(completions: &BTreeMap<usize, Vec<usize>>) -> bool {
        completions
            .values()
            .any(|batch| batch.len() > 1 && batch.first() != Some(&0) && batch.last() == Some(&0))
    }

    /// FR-126-AC-20's raw worker outcomes can finish out of order, while the
    /// helper returns each expansion at its original frontier position.
    #[trace("TC-1417", "FR-126-AC-20")]
    #[test]
    fn a_later_worker_finishes_first_without_reordering_results() {
        let worker_hook = hook(true);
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

    /// FR-126-AC-20: each worker configuration stops on its own named candidate bound.
    #[trace("TC-1417", "FR-126-AC-20")]
    #[test]
    fn candidate_bound_is_enforced_with_each_worker_count() {
        for workers in [1, 2, 4, 64] {
            let outcome = run(workers, 1_200, false);
            let outcome = outcome.expect("the worker request is valid");
            let (stop, _) = stopped(&outcome);
            assert_eq!(stop.setting, Some(ModelCheckLimit::MaxCandidates.setting()));
            assert_eq!(stop.bound, Some(1_200));
        }
    }

    #[trace("TC-1417", "FR-126-AC-20")]
    #[test]
    fn a_single_worker_cancellation_keeps_its_typed_stop() {
        let outcome = run(1, 1_200, true);
        let outcome = outcome.expect("the worker request is valid");
        let (stop, _) = stopped(&outcome);
        assert_eq!(stop.cause, StopCause::Cancelled);
        assert_eq!(stop.setting, None);
        assert_eq!(stop.bound, None);
    }
}

#[cfg(test)]
mod prepare_stop_tests {
    use super::*;
    use fsl_foundation::stop_record::StopCause;

    /// QSL-4271 FND-007: a cancel or value-limit stop of a TP-4 instance translation
    /// settles as the run's own stop, like `prepare`'s. No owning AC.
    #[test]
    fn an_instance_translation_stop_settles_as_the_runs_stop() {
        let cancelled = ModelCheckRefusal::Item(ItemRefusal::Automaton(AutomatonError::Cancelled(
            filament_exact::CancelCause::Requested,
        )));
        assert!(matches!(
            prepare_stop::<ModelTransition>(cancelled),
            Ok(ModelCheckOutcome::Stopped {
                stop,
                ..
            }) if stop.cause == StopCause::Cancelled
        ));
        let limit = ModelCheckRefusal::Item(ItemRefusal::Stopped(
            filament_exact::StopRecord::from_kernel(
                filament_exact::Stop::ValueLimit {
                    limit: filament_exact::LimitKind::IntegerBits,
                    bound: 3,
                    needed: filament_exact::Needed::Exact(4),
                },
                filament_exact::limit_setting(filament_exact::LimitKind::IntegerBits),
            )
            .expect("integer bit exhaustion is a portable stop"),
        ));
        fsl_eval::simulation::test_route::with_ctx(|ctx| {
            assert!(matches!(
                settle_stop::<ModelTransition>(Err(limit), ctx),
                Ok(ModelCheckOutcome::Stopped { stop, .. })
                    if stop.cause == fsl_foundation::stop_record::StopCause::ValueLimit
                    && stop.bound == Some(3)
            ));
        });
    }
}
