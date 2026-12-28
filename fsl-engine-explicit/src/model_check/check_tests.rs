// SPDX-License-Identifier: AGPL-3.0-or-later
#[cfg(test)]
mod worker_determinism_tests {
    use super::*;
    use crate::counter;
    use crate::counter::CounterStarts as _;
    use crate::model_check::{
        NativePreparationLimits, NativePreparationRoute, NativeRefusalCode, NativeRefusalLocus,
        NativeUnsupportedConstruct,
    };
    use crate::units::{config_object, unit, Atoms, Domain, World};
    use filament_semantic_value::checking::CheckMode;
    use fsl_eval::simulation::model::ModelSystem;
    use fsl_eval::simulation::test_route::with_ctx;
    use fsl_eval::simulation::{
        ExpansionFailure, NativeKernelCompileError, NativeKernelCompiler,
        NativeKernelPreparationMeter, NativeKernelPreparationStopped,
    };
    use fsl_foundation::stop_record::{StopCause, StopRecord};
    use fsl_replay_base::limits::model_check_limits::ModelCheckLimits;
    use fsl_replay_base::model_check::item::ModelCheckItem;
    use fsl_replay_base::model_check::outcome::ModelCheckOutcome;
    use fsl_replay_base::result::terminal_data::ModelCheckLimit;
    use fsl_route::reductions::Reductions;
    use ix_trace_rs::trace;
    use std::sync::atomic::{AtomicUsize, Ordering};
    use std::sync::Arc;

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

    #[derive(Debug)]
    struct StopDuringNativeCompile(Arc<AtomicUsize>);

    impl NativeKernelCompiler for StopDuringNativeCompile {
        fn compile(
            &self,
            _ir: fsl_eval::simulation::NativeModelIr,
            meter: &mut dyn NativeKernelPreparationMeter,
        ) -> Result<Arc<dyn fsl_eval::simulation::NativeSuccessorKernel>, NativeKernelCompileError>
        {
            self.0.fetch_add(1, Ordering::Relaxed);
            meter
                .retain_code(1)
                .map_err(|NativeKernelPreparationStopped| {
                    NativeKernelCompileError::PreparationStopped
                })?;
            Err(NativeKernelCompileError::Backend)
        }
    }

    fn finite_safety_world() -> (World, Atoms<'static>) {
        let mut domain = Domain::config_version().with_versions_up_to(2);
        let mut model: serde_json::Value = serde_json::from_slice(&domain.document).unwrap();
        model["types"][1]["operations"][0]
            .as_object_mut()
            .expect("the model declares attemptUpdate")
            .remove("returns")
            .expect("the shipped fixture declares a result");
        domain.document = serde_json::to_vec(&model).unwrap();
        let text = unit(
            &domain,
            "Config",
            &crate::units::clause("c: Config::ConfigVersion", "", "always holds(true)"),
        );
        let world = World::new(domain, &text, &[("a", config_object(0))]);
        let letters = Atoms::new(&world, vec![Box::new(|_, _| true)]);
        (world, letters)
    }

    fn safety_request<'a>(
        world: &'a World,
        letters: &'a Atoms<'_>,
        native_prepare_limits: NativePreparationLimits,
        fingerprint: Option<FingerprintOptions>,
    ) -> ModelCheckRequest<'a> {
        ModelCheckRequest {
            subject: world.subject(),
            workers: 1,
            temporal_clock_selections: &[],
            item: ModelCheckItem::Clause {
                clause: &world.extra.clauses[0],
                letters,
            },
            max_depth: Some(0),
            limits: ModelCheckLimits::default(),
            fingerprint,
            spill_memory_ceiling_bytes: None,
            reductions: Reductions::default(),
            smt_encoding: Default::default(),
            smt_run: Default::default(),
            native_prepare_limits,
        }
    }

    #[derive(Debug)]
    struct CountNativeExpansions {
        compiled: Arc<AtomicUsize>,
        expanded: Arc<AtomicUsize>,
    }

    impl NativeKernelCompiler for CountNativeExpansions {
        fn compile(
            &self,
            _ir: fsl_eval::simulation::NativeModelIr,
            _meter: &mut dyn NativeKernelPreparationMeter,
        ) -> Result<Arc<dyn fsl_eval::simulation::NativeSuccessorKernel>, NativeKernelCompileError>
        {
            self.compiled.fetch_add(1, Ordering::Relaxed);
            Ok(Arc::new(CountedExpansion(Arc::clone(&self.expanded))))
        }
    }

    struct CountedExpansion(Arc<AtomicUsize>);

    impl fsl_eval::simulation::NativeSuccessorKernel for CountedExpansion {
        fn successors(
            &self,
            _system: &ModelSystem<'_>,
            _state: &ModelSimState,
            _ctx: &mut EvalContext<'_>,
        ) -> Result<Expansion<ModelTransition, ModelSimState, ModelFinding>, ExpansionFailure>
        {
            self.0.fetch_add(1, Ordering::Relaxed);
            Err(ExpansionFailure::Stopped(cancellation_stop()))
        }
    }

    #[test]
    #[trace("FR-1070-AC-1", "FR-126-AC-20")]
    fn native_search_does_not_expand_a_rejecting_fifo_head() {
        let (world, _) = finite_safety_world();
        let letters = Atoms::new(&world, vec![Box::new(|_, _| false)]);
        for workers in [1, 2, 4] {
            let compiled = Arc::new(AtomicUsize::new(0));
            let expanded = Arc::new(AtomicUsize::new(0));
            let compiler = Arc::new(CountNativeExpansions {
                compiled: Arc::clone(&compiled),
                expanded: Arc::clone(&expanded),
            });
            let mut request =
                safety_request(&world, &letters, NativePreparationLimits::default(), None);
            request.workers = workers;
            request.max_depth = None;
            request.subject.simulation.input = request
                .subject
                .simulation
                .input
                .with_native_kernel_compiler(compiler);
            let outcome = with_ctx(|ctx| check_model(request, ctx)).unwrap();
            assert!(matches!(outcome, ModelCheckOutcome::Violated { .. }));
            assert_eq!(compiled.load(Ordering::Relaxed), 1);
            assert_eq!(expanded.load(Ordering::Relaxed), 0);
        }
    }

    #[test]
    #[trace("FR-1070-AC-7")]
    fn native_preparation_stop_is_typed_and_does_not_fall_back() {
        let (world, letters) = finite_safety_world();
        let calls = Arc::new(AtomicUsize::new(0));
        let compiler: Arc<dyn NativeKernelCompiler> =
            Arc::new(StopDuringNativeCompile(Arc::clone(&calls)));
        let mut subject = world.subject();
        subject.simulation.input = subject
            .simulation
            .input
            .clone()
            .with_native_kernel_compiler(compiler);
        let mut request = safety_request(
            &world,
            &letters,
            NativePreparationLimits {
                compile_work_units: 1_000_000,
                code_bytes: 0,
            },
            None,
        );
        request.subject = subject;

        let outcome = with_ctx(|ctx| check_model(request, ctx))
            .expect("a native preparation stop settles the run");
        assert_eq!(calls.load(Ordering::Relaxed), 1);
        let ModelCheckOutcome::Stopped { stop, stats } = outcome else {
            panic!("expected the native preparation stop, got {outcome:?}");
        };
        assert_eq!(stop.cause, StopCause::StorageLimit);
        assert_eq!(stop.setting, Some("model_check.native_prepare_code_bytes"));
        assert_eq!(stop.bound, Some(0));
        assert!(stop.needed.as_ref().is_some_and(|needed| {
            needed.amount == filament_exact::Needed::AtLeast(1)
                && needed.unit == fsl_foundation::stop_record::StopUnit::Bytes
        }));
        assert_eq!(stats.product_states, 0);
    }

    #[test]
    #[trace("FR-1070-AC-6", "FR-1070-AC-8")]
    fn zero_work_limit_stops_before_native_export_or_compiler() {
        let (world, letters) = finite_safety_world();
        let calls = Arc::new(AtomicUsize::new(0));
        let mut subject = world.subject();
        subject.simulation.input = subject
            .simulation
            .input
            .clone()
            .with_native_kernel_compiler(Arc::new(StopDuringNativeCompile(Arc::clone(&calls))));
        let mut request = safety_request(
            &world,
            &letters,
            NativePreparationLimits {
                compile_work_units: 0,
                code_bytes: 1_000_000,
            },
            None,
        );
        request.subject = subject;

        let outcome = with_ctx(|ctx| check_model(request, ctx))
            .expect("the work-limit stop is returned as a settled run outcome");
        assert_eq!(calls.load(Ordering::Relaxed), 0);
        let ModelCheckOutcome::Stopped { stop, .. } = outcome else {
            panic!("expected the native preparation work stop, got {outcome:?}");
        };
        assert_eq!(stop.cause, StopCause::SearchLimit);
        assert_eq!(stop.setting, Some("model_check.native_prepare_work_units"));
        assert_eq!(stop.bound, Some(0));
        assert!(stop.needed.as_ref().is_some_and(|needed| {
            needed.amount == filament_exact::Needed::AtLeast(1)
                && needed.unit == fsl_foundation::stop_record::StopUnit::Count
        }));
    }

    #[test]
    #[trace("FR-1070-AC-5")]
    fn deadlock_request_has_typed_direct_native_refusal() {
        let (world, letters) = finite_safety_world();
        let calls = Arc::new(AtomicUsize::new(0));
        let mut subject = world.subject();
        subject.simulation.input = subject
            .simulation
            .input
            .clone()
            .with_native_kernel_compiler(Arc::new(StopDuringNativeCompile(Arc::clone(&calls))));
        let mut request = safety_request(
            &world,
            &letters,
            NativePreparationLimits::default(),
            None,
        );
        request.subject = subject;
        request.item = ModelCheckItem::DeadlockFreedom;

        let route = with_ctx(|ctx| {
            let system = ModelSystem::new(request.subject.simulation.clone(), ctx)
                .expect("the reference system is available for the direct API");
            super::prepare_native_successors(&request, &system, ctx)
        })
        .expect("unsupported request item produces a typed route refusal");
        let NativePreparationRoute::ReferenceRefused(refusal) = route else {
            panic!("the direct preparation API must preserve the refusal: {route:?}");
        };
        assert_eq!(refusal.code, NativeRefusalCode::Unsupported);
        assert_eq!(refusal.construct, NativeUnsupportedConstruct::TemporalRequest);
        assert_eq!(
            refusal.locus,
            NativeRefusalLocus::RequestMember {
                path: "request.item.deadlock_freedom".to_owned(),
            }
        );
        assert_eq!(calls.load(Ordering::Relaxed), 0);
    }

    #[test]
    #[trace("FR-1070-AC-5")]
    fn unsupported_checked_call_routes_to_reference_without_compiler_call() {
        let document = counter::document(false);
        let contract = counter::CONTRACT.replace("self.value < 3", "IsZero(self.value)");
        let body = format!(
            "function IsZero using v(x: Int[0, 3]): Boolean pure {{ x = 0 }}\n\
             {contract}\n\
             temporal C using t0 over (c: M::Counter) clock \"model-steps\" on origin {{ always holds(true) }}\n"
        );
        let package = counter::package_with_mode(&document, &body, CheckMode::Linked);
        let mut documents = crate::shared_world::ModelDocuments::new(document);
        let initial = vec![documents.start("initial", &[("a", 0)])];
        let mut subject = counter::subject(&package, &documents, initial, &["a"]);
        let calls = Arc::new(AtomicUsize::new(0));
        let compiler: Arc<dyn NativeKernelCompiler> =
            Arc::new(StopDuringNativeCompile(Arc::clone(&calls)));
        subject.simulation.input = subject
            .simulation
            .input
            .clone()
            .with_native_kernel_compiler(compiler);
        let letters = counter::Letters {
            atom: |_| Some(true),
        };
        let request = ModelCheckRequest {
            subject,
            workers: 1,
            temporal_clock_selections: &[],
            item: ModelCheckItem::Clause {
                clause: package.checked().temporal_clauses()[0].clause(),
                letters: &letters,
            },
            max_depth: Some(0),
            limits: ModelCheckLimits::default(),
            fingerprint: None,
            spill_memory_ceiling_bytes: None,
            reductions: Reductions::default(),
            smt_encoding: Default::default(),
            smt_run: Default::default(),
            native_prepare_limits: NativePreparationLimits::default(),
        };
        let refusal = with_ctx(|ctx| {
            let system = ModelSystem::new(request.subject.simulation.clone(), ctx)
                .expect("the profile request admits its reference model");
            super::prepare_native_successors(&request, &system, ctx)
        })
        .expect("unsupported profile selects the reference route");
        let NativePreparationRoute::ReferenceRefused(refusal) = refusal else {
            panic!("the direct prep API must preserve a typed refusal: {refusal:?}");
        };
        assert_eq!(refusal.code, NativeRefusalCode::Unsupported);
        assert!(matches!(refusal.locus, NativeRefusalLocus::Checked(_)));
        let outcome = with_ctx(|ctx| check_model(request, ctx));
        assert!(
            outcome.is_ok(),
            "the reference route handles the request: {outcome:?}"
        );
        assert_eq!(calls.load(Ordering::Relaxed), 0);
    }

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
        );

        let refusal = with_ctx(|ctx| check_model(
            ModelCheckRequest {
                native_prepare_limits: Default::default(),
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
        ))
        .expect_err("zero cannot start an EN-1 run");

        assert!(matches!(refusal, ModelCheckRefusal::SpillMemoryCeiling));
    }

    struct RetainedLimit(u64);

    impl fsl_foundation::SettingLimits for RetainedLimit {
        fn bounds(&self) -> Vec<(fsl_foundation::Setting, u64)> {
            vec![(fsl_foundation::Setting::AnalysisRetainedBytes, self.0)]
        }

        fn set_bound(&mut self, setting: fsl_foundation::Setting, bound: u64) -> bool {
            let retained = setting == fsl_foundation::Setting::AnalysisRetainedBytes;
            if retained {
                self.0 = bound;
            }
            retained
        }
    }

    /// Run the counter deadlock check under `allowance` retained bytes and
    /// return its outcome with the bytes the run paid.
    fn retained_counter(
        spill_memory_ceiling_bytes: Option<u64>,
        fingerprint: Option<FingerprintOptions>,
        allowance: u64,
    ) -> (Result<ModelCheckOutcome, ModelCheckRefusal>, u64) {
        let document = counter::document(false);
        let package = counter::package_with_mode(&document, counter::CONTRACT, CheckMode::Linked);
        let mut documents = crate::shared_world::ModelDocuments::new(document);
        let initial = vec![documents.start("initial", &[("a", 0)])];
        let subject = counter::subject(&package, &documents, initial, &["a"]);
        with_ctx(|ctx| {
        let retained = fsl_foundation::budget::Budget::from_settings(
            &RetainedLimit(allowance), ctx.bounds().cancel(),
        );
        let result = check_model_with_probe(
            ModelCheckRequest {
                native_prepare_limits: Default::default(),
                subject,
                workers: 1,
                temporal_clock_selections: &[],
                item: ModelCheckItem::DeadlockFreedom,
                max_depth: None,
                limits: ModelCheckLimits::default(),
                fingerprint,
                spill_memory_ceiling_bytes,
                reductions: Reductions::default(),
                smt_encoding: Default::default(),
                smt_run: Default::default(),
            },
            false,
            &retained,
            None,
            #[cfg(feature = "engine-probe")]
            None,
            None,
            ctx,
        )
        .map(|run| run.outcome);
        let paid = retained
            .consumed(fsl_foundation::Setting::AnalysisRetainedBytes)
            .expect("the retained setting is metered");
        (result, paid)
        })
    }

    #[test]
    #[trace("FR-126-AC-34", "FR-255-AC-40", "TC-3245")]
    fn retained_bytes_are_charged_the_same_with_spill_on_and_off() {
        let fingerprint = FingerprintOptions {
            bits: super::super::FingerprintBits::Bits64,
            seed: super::super::FingerprintSeed::from_hex(&"cd".repeat(32)).expect("fixed seed"),
        };
        for fingerprint in [None, Some(fingerprint)] {
            let (reference, paid) = retained_counter(None, fingerprint, 1_000_000);
            assert!(matches!(
                reference.expect("the counter check settles"),
                ModelCheckOutcome::Violated { .. }
            ));
            assert!(paid > 0);
            for ceiling in [None, Some(1024)] {
                let (exact, exact_paid) = retained_counter(ceiling, fingerprint, paid);
                assert!(
                    matches!(exact, Ok(ModelCheckOutcome::Violated { .. })),
                    "the exact logical allowance suffices with ceiling {ceiling:?}"
                );
                assert_eq!(exact_paid, paid, "ceiling {ceiling:?} pays the same bytes");

                let (short, _) = retained_counter(ceiling, fingerprint, paid - 1);
                assert!(
                    matches!(
                        short,
                        Ok(ModelCheckOutcome::Stopped {
                            stop,
                            ..
                        }) if stop.setting == Some(ModelCheckLimit::AnalysisRetainedBytes.setting())
                    ),
                    "one byte short stops on the retained limit with ceiling {ceiling:?}"
                );
            }
        }
    }

    #[test]
    #[trace("FR-126-AC-27", "FR-125-AC-16", "FR-940-AC-61")]
    fn the_instance_fold_moves_the_selected_runtime_with_its_outcome() {
        let document = counter::document(false);
        let package = counter::package_with_mode(&document, counter::CONTRACT, CheckMode::Linked);
        let mut documents = crate::shared_world::ModelDocuments::new(document);
        let initial = vec![documents.start("initial", &[("a", 0)])];
        let system = || with_ctx(|ctx| {
            ModelSystem::new(
                counter::subject(
                    &package,
                    &documents,
                    initial.clone(),
                    &["a"],
                )
                .simulation,
                ctx,
            )
            .expect("actual admitted runtime")
        });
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
        let subject = counter::subject(&package, &documents, initial, &["a"]);
        let fingerprint = FingerprintOptions {
            bits: super::super::FingerprintBits::Bits64,
            seed: super::super::FingerprintSeed::from_hex(&"cd".repeat(32))
                .expect("a valid fixed seed"),
        };

        let outcome = with_ctx(|ctx| check_model(
            ModelCheckRequest {
                native_prepare_limits: Default::default(),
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
        ))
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
        let cancelled = combine_with_earlier(stopped(cancellation_stop()), kept()).expect("combined");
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
        );
        subject.simulation.limits.expansion.max_candidates = max_candidates;
        let worker_hook = hook(workers > 1, cancel_after_merged);
        WORKER_TEST_HOOK.with(|slot| *slot.borrow_mut() = Some(Arc::clone(&worker_hook)));
        WORKER_TEST_FRONTIER.with(|frontier| frontier.borrow_mut().clear());
        WORKER_TEST_MERGE.set(None);
        WORKER_TEST_STOP_MERGE.set(None);
        let outcome = with_ctx(|ctx| check_model(
            ModelCheckRequest {
                native_prepare_limits: Default::default(),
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
        ));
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

    fn stopped(outcome: &ModelCheckOutcome) -> (&fsl_foundation::stop_record::StopRecord, RunStats) {
        match outcome {
            ModelCheckOutcome::Stopped {
                stop,
                stats,
            } => (stop, *stats),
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
            let (stop, stats) = stopped(&outcome);
            assert_eq!(stop.setting, Some(ModelCheckLimit::MaxCandidates.setting()));
            assert_eq!(stop.bound, Some(1_200));
            assert_eq!(evidence.stopped_at_merge, Some(6));
            assert_eq!(
                stats,
                RunStats {
                    generated_model_initial_states: 1,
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
        assert_eq!(sequential_stop.0.cause, StopCause::Cancelled);
        assert_eq!(sequential_stop.0.setting, None);
        assert_eq!(
            sequential_stop.1,
            RunStats {
                generated_model_initial_states: 1,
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
        assert_eq!(parallel_stop.0.cause, StopCause::Cancelled);
        assert_eq!(parallel_stop.0, sequential_stop.0);
        assert_eq!(parallel_stop.1, sequential_stop.1);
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
    use filament_exact::Cancel;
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
