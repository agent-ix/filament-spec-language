// SPDX-License-Identifier: AGPL-3.0-or-later
//! A checked finite model must give the same EN-1 result through the JIT route.
mod scalar_discovery;

use filament_checked::model::temporal::FormulaNodeId;
use filament_exact::Cancel;
use fsl_analyze::model_check::{check_model, ModelCheckRequest};
use fsl_engine_explicit::model_check::{
    check_model_with_native_preparation_limits, NativePreparationLimits,
};
use fsl_eval::context::EvalContext;
use fsl_eval::model_subject::{AtomStop, ModelInstance, ModelLetters};
use fsl_eval::simulation::{
    model::{ModelSimState, NativeKernelPreparationMeter, NativeKernelPreparationStopped},
    ExpansionFailure, ExplorationLimits, InitialStream, NativeCandidatePhase,
    NativeCandidatePhaseObserver, NativeCandidatePhaseReply, NativeCandidateVerifierBinding,
    NativeExpansionPageEvent, NativeKernelPreparationCapability, NativeKernelProviderFailure,
    NativeParentOrdinal, NativeRowOrdinal, NativeStoredParentRange, NativeStoredParentRow,
    TransitionSystem,
};
use fsl_eval::temporal::AtomReading;
use fsl_replay::{ModelCheckItem, ModelCheckLimits};
use fsl_route::reductions::Reductions;
use ix_trace_rs::trace;

use crate::graph_world::{Field, Model, Object, Operation, World};
use crate::route::TestRoot;

#[derive(Debug)]
struct CountingCompiler(std::sync::atomic::AtomicUsize);

impl fsl_eval::simulation::NativeKernelCompiler for CountingCompiler {
    fn compile(
        &self,
        ir: std::sync::Arc<fsl_eval::simulation::model::native_ir::NativeModelIr>,
        meter: &mut dyn NativeKernelPreparationMeter,
    ) -> Result<
        std::sync::Arc<dyn fsl_eval::simulation::NativeSuccessorKernel>,
        fsl_eval::simulation::NativeKernelCompileError,
    > {
        assert!(ir.invariants.is_empty(), "C4 owns every current-state read");
        fsl_jit::NativeModelCompiler.compile(ir, meter)
    }

    fn compile_predicates(
        &self,
        batch: std::sync::Arc<fsl_eval::simulation::model::predicate_kernel::NativePredicateBatch>,
        meter: &mut dyn NativeKernelPreparationMeter,
    ) -> Result<
        Option<fsl_eval::simulation::model::predicate_kernel::NativeCompiledPredicates>,
        fsl_eval::simulation::NativeKernelCompileError,
    > {
        self.0.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
        fsl_jit::NativeModelCompiler.compile_predicates(batch, meter)
    }
}

#[derive(Debug)]
struct RebindingCompiler;

impl fsl_eval::simulation::NativeKernelCompiler for RebindingCompiler {
    fn compile(
        &self,
        ir: std::sync::Arc<fsl_eval::simulation::NativeModelIr>,
        meter: &mut dyn NativeKernelPreparationMeter,
    ) -> Result<
        std::sync::Arc<dyn fsl_eval::simulation::NativeSuccessorKernel>,
        fsl_eval::simulation::NativeKernelCompileError,
    > {
        fsl_jit::NativeModelCompiler.compile(std::sync::Arc::new((*ir).clone()), meter)
    }
}

fn new_stored_parent_range<'rows, 'model>(
    system: &'rows fsl_eval::simulation::model::ModelSystem<'model>,
    arena: &'rows fsl_eval::simulation::ModelRowArena,
    rows: &'rows [NativeStoredParentRow],
    ctx: &EvalContext<'_>,
    global_base: NativeRowOrdinal,
) -> NativeStoredParentRange<'rows, 'model> {
    NativeStoredParentRange::new(
        system,
        arena,
        rows,
        ctx,
        &mut || Ok::<(), std::convert::Infallible>(()),
        global_base,
    )
    .expect("stored parent rows retain their ordered packed-layout contract")
}

struct CounterZeroLetters<'a> {
    world: &'a crate::graph_world::World,
}

impl ModelLetters for CounterZeroLetters<'_> {
    crate::letters::unguarded!();

    fn atom(
        &self,
        _atom: FormulaNodeId,
        instance: &ModelInstance,
        state: &ModelSimState,
        _ctx: &mut EvalContext<'_>,
    ) -> Result<AtomReading, AtomStop> {
        Ok(if self.world.value(state, &instance.key, "f0") == 0 {
            AtomReading::True
        } else {
            AtomReading::False
        })
    }

    fn reads(&self, _atom: FormulaNodeId, _ctx: &EvalContext<'_>) -> crate::letters::Reads {
        crate::letters::unread()
    }
}

fn outcome(
    world: &World,
    compiled: bool,
    workers: usize,
    limits: ModelCheckLimits,
) -> fsl_replay::ModelCheckOutcome {
    let mut subject = world.subject(&["x"]);
    if compiled {
        subject.simulation.input = subject
            .simulation
            .input
            .clone()
            .with_native_kernel_compiler(std::sync::Arc::new(fsl_jit::NativeModelCompiler));
    }
    let letters = CounterZeroLetters { world };
    check_model(
        ModelCheckRequest {
            fingerprint: None,
            spill_memory_ceiling_bytes: None,
            subject,
            workers,
            temporal_clock_selections: &[],
            item: ModelCheckItem::Clause {
                clause: world.package.checked().temporal_clauses()[0].clause(),
                letters: &letters,
            },
            max_depth: None,
            limits,
            reductions: Reductions::default(),
            smt_encoding: Default::default(),
            smt_run: Default::default(),
        },
        &mut TestRoot::new().exec(),
    )
    .expect("the checked finite model produces a model-check result")
}

#[test]
#[trace("FR-1097-AC-9", "FR-1097-AC-10")]
fn admitted_invariant_executes_compiled_actions_and_predicates() {
    let model = Model {
        package: "test/native-invariant-profile",
        alias: "M",
        object: "Cell",
        population: "Cells",
        symmetric: false,
        fields: vec![Field {
            name: "f0",
            range: Some((0, 1)),
        }],
        operations: vec![Operation {
            name: "step",
            modifies: &["f0"],
        }],
    };
    let body = concat!(
        "pre CanStep using v on M::Cell::step { self.f0 = 0 }\n",
        "post Step using v on M::Cell::step { pre(self.f0) = 0 and self.f0 = 1 }\n",
        "invariant Safe using v on M::Cell at current { self.f0 = 0 }\n",
    );
    let cell: [Object<'_>; 1] = [("x", &[("f0", 0)])];
    let world = World::new(model, body, &[&cell]);
    let invariant = world
        .package
        .checked()
        .state_clauses()
        .iter()
        .find(|clause| clause.name() == "Safe")
        .expect("the invariant is checked");
    let compiler = std::sync::Arc::new(CountingCompiler(std::sync::atomic::AtomicUsize::new(0)));
    let probe = std::sync::Arc::new(AdmissionProbe::default());
    let mut subject = world.subject(&["x"]);
    subject.simulation.input = subject
        .simulation
        .input
        .clone()
        .with_native_kernel_compiler(compiler.clone())
        .with_native_probe(probe.clone())
        .with_independent_evidence(false);
    let outcome = check_model(
        ModelCheckRequest {
            subject,
            workers: 1,
            temporal_clock_selections: &[],
            fingerprint: None,
            spill_memory_ceiling_bytes: None,
            item: ModelCheckItem::Invariant {
                clause: fsl_replay::InvariantClause::of(invariant),
            },
            max_depth: None,
            limits: ModelCheckLimits::default(),
            reductions: Reductions::default(),
            smt_encoding: Default::default(),
            smt_run: Default::default(),
        },
        &mut TestRoot::new().exec(),
    )
    .expect("the profile completes under the exact engine");
    match outcome {
        fsl_replay::ModelCheckOutcome::Violated { stats, .. } => {
            assert!(
                stats.product_edges > 0,
                "the checked transition was explored"
            );
        }
        other => panic!("expected a native invariant counterexample, got {other:?}"),
    }
    assert_eq!(compiler.0.load(std::sync::atomic::Ordering::Relaxed), 1);
    assert!(probe.compiled_actions() > 0);
    assert!(probe.compiled_predicates() > 0);
}

#[test]
#[trace("FR-1097-AC-9", "FR-1097-AC-10")]
fn ordinary_invariant_with_no_initial_state_executes_no_prepared_sites() {
    use fsl_eval::simulation::model::NativeExecutionProbe;
    use fsl_replay::{ModelCheckOutcome, UndecidedCause};

    #[derive(Debug)]
    struct NoExecution;

    impl NativeExecutionProbe for NoExecution {
        fn preparing(&self) {}
        fn prepared(&self, _: &str, _: u64, _: u64) {}

        fn expanded(&self, _: u64, _: usize) {
            panic!("an empty root stream cannot expand a parent");
        }

        fn borrowed_operation(&self, _: bool) {
            panic!("an empty root stream has no action to execute");
        }

        fn borrowed_predicate(&self, _: bool) {
            panic!("an empty root stream has no predicate observation");
        }
    }

    let world = World::new(
        Model {
            package: "test/ordinary-invariant-no-roots",
            alias: "M",
            object: "Cell",
            population: "Cells",
            symmetric: false,
            fields: vec![Field {
                name: "f0",
                range: Some((0, 1)),
            }],
            operations: vec![Operation {
                name: "step",
                modifies: &["f0"],
            }],
        },
        concat!(
            "post Step using v on M::Cell::step { self.f0 = 1 }\n",
            "invariant Safe using v on M::Cell at current { self.f0 = 0 }\n",
        ),
        &[],
    );
    let invariant = world
        .package
        .checked()
        .state_clauses()
        .iter()
        .find(|clause| clause.name() == "Safe")
        .unwrap();
    for compiler_available in [false, true] {
        let mut subject = world.subject(&["x"]);
        subject.simulation.input = subject
            .simulation
            .input
            .with_independent_evidence(false)
            .with_native_probe(std::sync::Arc::new(NoExecution));
        if compiler_available {
            subject.simulation.input = subject
                .simulation
                .input
                .with_native_kernel_compiler(std::sync::Arc::new(fsl_jit::NativeModelCompiler));
        }
        let outcome = check_model(
            ModelCheckRequest {
                subject,
                workers: 1,
                temporal_clock_selections: &[],
                fingerprint: None,
                spill_memory_ceiling_bytes: None,
                item: ModelCheckItem::Invariant {
                    clause: fsl_replay::InvariantClause::of(invariant),
                },
                max_depth: None,
                limits: ModelCheckLimits::default(),
                reductions: Reductions::default(),
                smt_encoding: Default::default(),
                smt_run: Default::default(),
            },
            &mut TestRoot::new().exec(),
        )
        .unwrap();
        assert!(
            matches!(&outcome, ModelCheckOutcome::Undecided {
                cause: UndecidedCause::NoInitialState,
                stats,
            } if *stats == Default::default()),
            "compiler available: {compiler_available}, outcome: {outcome:?}"
        );
    }
}

#[test]
#[trace("FR-1070-AC-7", "FR-1070-AC-8")]
fn multi_object_native_preparation_limit_stops_before_search() {
    let model = Model {
        package: "test/native-invariant-non-singleton",
        alias: "M",
        object: "Cell",
        population: "Cells",
        symmetric: false,
        fields: vec![Field {
            name: "f0",
            range: Some((0, 1)),
        }],
        operations: vec![Operation {
            name: "step",
            modifies: &["f0"],
        }],
    };
    let body = concat!(
        "pre CanStep using v on M::Cell::step { self.f0 = 0 }\n",
        "post Step using v on M::Cell::step { pre(self.f0) = 0 and self.f0 = 1 }\n",
        "invariant Safe using v on M::Cell at current { self.f0 = 0 }\n",
    );
    let cells: [Object<'_>; 2] = [("x", &[("f0", 0)]), ("y", &[("f0", 0)])];
    let world = World::new(model, body, &[&cells]);
    let invariant = world
        .package
        .checked()
        .state_clauses()
        .iter()
        .find(|clause| clause.name() == "Safe")
        .expect("the invariant is checked");
    let compiler = std::sync::Arc::new(CountingCompiler(std::sync::atomic::AtomicUsize::new(0)));
    let probe = std::sync::Arc::new(AdmissionProbe::default());
    let mut subject = world.subject(&["x", "y"]);
    subject.simulation.input = subject
        .simulation
        .input
        .clone()
        .with_native_kernel_compiler(compiler.clone())
        .with_native_probe(probe.clone())
        .with_independent_evidence(false);
    let outcome = check_model_with_native_preparation_limits(
        ModelCheckRequest {
            subject,
            workers: 1,
            temporal_clock_selections: &[],
            fingerprint: None,
            spill_memory_ceiling_bytes: None,
            item: ModelCheckItem::Invariant {
                clause: fsl_replay::InvariantClause::of(invariant),
            },
            max_depth: None,
            limits: ModelCheckLimits::default(),
            reductions: Reductions::default(),
            smt_encoding: Default::default(),
            smt_run: Default::default(),
        },
        NativePreparationLimits { code_bytes: 0 },
        &mut TestRoot::new().exec(),
    )
    .expect("the selected native preparation limit is reported as an outcome");
    assert_eq!(compiler.0.load(std::sync::atomic::Ordering::Relaxed), 1);
    assert_eq!(probe.compiled_actions(), 0);
    assert_eq!(probe.compiled_predicates(), 0);
    let fsl_replay::ModelCheckOutcome::Stopped { stop, stats } = outcome else {
        panic!("the native preparation cap must stop before search");
    };
    assert_eq!(
        stop.cause,
        fsl_foundation::stop_record::StopCause::StorageLimit
    );
    assert_eq!(stop.setting, Some("model_check.native_prepare_code_bytes"));
    assert_eq!(stop.bound, Some(0));
    assert_eq!(
        stop.needed.is_some_and(|needed| {
            needed.unit == fsl_foundation::stop_record::StopUnit::Bytes
                && match needed.amount {
                    filament_exact::Needed::Exact(amount)
                    | filament_exact::Needed::AtLeast(amount) => amount > 0,
                    filament_exact::Needed::Unrepresentable => true,
                }
        }),
        true
    );
    assert_eq!(stats.product_states, 0);
    assert_eq!(stats.product_edges, 0);
}

#[test]
#[trace("FR-1070-AC-1", "FR-1097-AC-9", "FR-1097-AC-10")]
fn named_constraint_keeps_packed_actions_and_reads_only_the_demanded_claim() {
    let model = Model {
        package: "test/native-invariant-state-constraint",
        alias: "M",
        object: "Cell",
        population: "Cells",
        symmetric: false,
        fields: vec![Field {
            name: "f0",
            range: Some((0, 1)),
        }],
        operations: vec![Operation {
            name: "step",
            modifies: &["f0"],
        }],
    };
    let body = concat!(
        "post Step using v on M::Cell::step { self.f0 = 1 }\n",
        "constraint Low using v on M::Cell at current { self.f0 <= 1 }\n",
        "invariant Unrequested using v on M::Cell at current { self.f0 = 1 }\n",
        "invariant Safe using v on M::Cell at current { self.f0 = 0 }\n",
    );
    let cell: [Object<'_>; 1] = [("x", &[("f0", 0)])];
    let world = World::new(model, body, &[&cell]);
    let invariant = world
        .package
        .checked()
        .state_clauses()
        .iter()
        .find(|clause| clause.name() == "Safe")
        .expect("the invariant is checked");
    let compiler = std::sync::Arc::new(CountingCompiler(std::sync::atomic::AtomicUsize::new(0)));
    let probe = std::sync::Arc::new(AdmissionProbe::default());
    let mut subject = world.subject(&["x"]);
    subject.simulation.input = subject
        .simulation
        .input
        .clone()
        .with_native_kernel_compiler(compiler.clone())
        .with_native_probe(probe.clone())
        .with_independent_evidence(false);
    let outcome = check_model(
        ModelCheckRequest {
            subject,
            workers: 1,
            temporal_clock_selections: &[],
            fingerprint: None,
            spill_memory_ceiling_bytes: None,
            item: ModelCheckItem::Invariant {
                clause: fsl_replay::InvariantClause::of(invariant),
            },
            max_depth: None,
            limits: ModelCheckLimits::default(),
            reductions: Reductions::default(),
            smt_encoding: Default::default(),
            smt_run: Default::default(),
        },
        &mut TestRoot::with_limits(
            fsl_foundation::setting::default_value_limits(),
            &filament_exact::Cancel::new(),
        )
        .exec(),
    )
    .expect("the selected invariant uses independent preparation");
    assert_eq!(compiler.0.load(std::sync::atomic::Ordering::Relaxed), 1);
    assert_eq!(
        probe
            .positions_ready
            .load(std::sync::atomic::Ordering::Relaxed),
        1
    );
    assert_eq!(probe.compiled_actions(), 1);
    assert_eq!(
        probe.compiled_predicates(),
        2,
        "one root read and one failing child read"
    );
    let fsl_replay::ModelCheckOutcome::Violated { counterexample, .. } = outcome else {
        panic!("the selected invariant fails only on the written successor");
    };
    assert_eq!(counterexample.prefix.len(), 1);
    assert_counterexample_replays(&world, &counterexample);
}

#[test]
#[trace("FR-1070-AC-1")]
fn compiled_small_counter_grid_matches_reference_across_workers_and_budget_stop() {
    let model = Model {
        package: "test/native-compiled-toggle",
        alias: "M",
        object: "Cell",
        population: "Cells",
        symmetric: false,
        fields: vec![Field {
            name: "f0",
            range: Some((0, 1)),
        }],
        operations: vec![Operation {
            name: "step",
            modifies: &["f0"],
        }],
    };
    let body = concat!(
        "pre CanStep using v on M::Cell::step { self.f0 = 0 }\n",
        "post Step using v on M::Cell::step { pre(self.f0) = 0 and self.f0 = 1 }\n",
        "temporal NativeOracle using t over (c: M::Cell) on origin { always holds(c.f0 = 0) }\n",
    );
    let profile = "profile t = \"filament.temporal.infinite-trace/v1\";\n";
    let cell: [Object<'_>; 1] = [("x", &[("f0", 0)])];
    let world = World::with_profiles(model, profile, body, &[&cell]);
    let scenarios = [
        ("complete", ModelCheckLimits::default()),
        (
            "transition budget stop",
            ModelCheckLimits {
                limits: ExplorationLimits::default().with_max_transitions(0),
                ..ModelCheckLimits::default()
            },
        ),
    ];
    for (scenario, limits) in scenarios {
        let reference = outcome(&world, false, 1, limits);
        for workers in [1, 2, 4] {
            let compiled = outcome(&world, true, workers, limits);
            assert_eq!(
                format!("{compiled:?}"),
                format!("{reference:?}"),
                "compiled result, counterexample, and stops match EN-1 reference for {scenario} with {workers} worker(s)"
            );
        }
    }
}

struct PreparationMeter;

impl NativeKernelPreparationMeter for PreparationMeter {
    fn visit(&mut self) -> Result<(), NativeKernelPreparationStopped> {
        Ok(())
    }

    fn retain_code(&mut self, _bytes: u64) -> Result<(), NativeKernelPreparationStopped> {
        Ok(())
    }
}

#[derive(Default)]
struct RecordingPreparationMeter {
    visits: u64,
    retained_bytes: u64,
    reuse_capability: Option<NativeKernelPreparationCapability>,
}

impl NativeKernelPreparationMeter for RecordingPreparationMeter {
    fn visit(&mut self) -> Result<(), NativeKernelPreparationStopped> {
        self.visits = self.visits.saturating_add(1);
        Ok(())
    }

    fn retain_code(&mut self, bytes: u64) -> Result<(), NativeKernelPreparationStopped> {
        self.retained_bytes = self.retained_bytes.saturating_add(bytes);
        Ok(())
    }

    fn reuse_capability(&self) -> Option<NativeKernelPreparationCapability> {
        self.reuse_capability.clone()
    }

    fn check_reuse(&mut self) -> Result<(), NativeKernelPreparationStopped> {
        Ok(())
    }
}

struct BudgetPreparationMeter {
    visit_limit: u64,
    byte_limit: u64,
    visits: u64,
    retained_bytes: u64,
}

impl BudgetPreparationMeter {
    fn new(visit_limit: u64, byte_limit: u64) -> Self {
        Self {
            visit_limit,
            byte_limit,
            visits: 0,
            retained_bytes: 0,
        }
    }
}

impl NativeKernelPreparationMeter for BudgetPreparationMeter {
    fn visit(&mut self) -> Result<(), NativeKernelPreparationStopped> {
        if self.visits >= self.visit_limit {
            return Err(NativeKernelPreparationStopped);
        }
        self.visits += 1;
        Ok(())
    }

    fn retain_code(&mut self, bytes: u64) -> Result<(), NativeKernelPreparationStopped> {
        let Some(retained_bytes) = self.retained_bytes.checked_add(bytes) else {
            return Err(NativeKernelPreparationStopped);
        };
        if retained_bytes > self.byte_limit {
            return Err(NativeKernelPreparationStopped);
        }
        self.retained_bytes = retained_bytes;
        Ok(())
    }
}

struct FailingPhaseObserver {
    binding: NativeCandidateVerifierBinding,
}

struct RecordingPhaseObserver<'a> {
    verifier: fsl_jit::NativeModelVerifier<'a>,
    seen: Vec<(
        NativeCandidatePhase,
        NativeParentOrdinal,
        NativeRowOrdinal,
        Option<u32>,
        Option<u32>,
    )>,
}

impl NativeCandidatePhaseObserver for RecordingPhaseObserver<'_> {
    fn binding(&self, operation: u32) -> Option<&NativeCandidateVerifierBinding> {
        NativeCandidatePhaseObserver::binding(&self.verifier, operation)
    }

    fn verify(
        &mut self,
        batch: &fsl_eval::simulation::NativePreparedCandidateBatch,
    ) -> Result<NativeCandidatePhaseReply, NativeKernelProviderFailure> {
        let row = batch.rows().first().expect("phase hook emits one row");
        self.seen.push((
            batch.phase(),
            row.parent,
            row.ordinal,
            row.precondition.map(|identity| identity.index),
            row.postcondition.map(|identity| identity.index),
        ));
        NativeCandidatePhaseObserver::verify(&mut self.verifier, batch)
    }
}

impl NativeCandidatePhaseObserver for FailingPhaseObserver {
    fn binding(&self, operation: u32) -> Option<&NativeCandidateVerifierBinding> {
        (self.binding.operation_index() == operation).then_some(&self.binding)
    }

    fn verify(
        &mut self,
        _batch: &fsl_eval::simulation::NativePreparedCandidateBatch,
    ) -> Result<NativeCandidatePhaseReply, NativeKernelProviderFailure> {
        Err(NativeKernelProviderFailure::Backend)
    }
}

type CandidateIdentity = (
    u128,
    u32,
    u32,
    Vec<u128>,
    fsl_eval::simulation::NativeExpansionCandidateDisposition,
    Option<Vec<u8>>,
    Vec<(u32, u32)>,
);

fn candidate_identity(
    candidate: fsl_eval::simulation::NativeExpansionCandidate,
) -> CandidateIdentity {
    (
        candidate.ordinal.0,
        candidate.operation,
        candidate.receiver,
        candidate.argument_ranks,
        candidate.disposition,
        candidate.post_state,
        candidate
            .writes
            .into_iter()
            .map(|write| (write.object, write.field))
            .collect(),
    )
}

fn preflight_cursor(
    system: &fsl_eval::simulation::model::ModelSystem<'_>,
    parent: NativeParentOrdinal,
    global: NativeRowOrdinal,
    packed: &[u8],
    ctx: &mut EvalContext<'_>,
) -> fsl_eval::simulation::NativeParentPreflight {
    match system
        .native_parent_preflight(
            parent,
            global,
            fsl_eval::simulation::model::NativeExpansionParent::Packed(packed),
            ctx,
            u64::MAX,
            u64::MAX,
        )
        .expect("the prepared provider exposes parent preflight")
        .expect("the fixture parent preflights")
    {
        fsl_eval::simulation::NativeParentPreflightResult::Ready(preflight) => preflight,
        fsl_eval::simulation::NativeParentPreflightResult::Paused { .. } => {
            panic!("unbounded fixture preflight does not pause")
        }
    }
}

#[test]
#[trace("FR-1070-AC-1")]
fn prepared_cursor_matches_synchronous_provider_at_every_candidate_split() {
    let model = Model {
        package: "test/native-cursor-splits",
        alias: "M",
        object: "Cell",
        population: "Cells",
        symmetric: false,
        fields: vec![
            Field {
                name: "f0",
                range: Some((0, 1)),
            },
            Field {
                name: "f1",
                range: Some((0, 1)),
            },
        ],
        operations: vec![Operation {
            name: "step",
            modifies: &["f0", "f1"],
        }],
    };
    let body = concat!(
        "pre CanStep using v on M::Cell::step { self.f0 = 0 }\n",
        "post Step using v on M::Cell::step { pre(self.f0) = 0 and self.f0 = 1 }\n",
    );
    let cells: [Object<'_>; 2] = [
        ("x", &[("f0", 0), ("f1", 0)]),
        ("y", &[("f0", 0), ("f1", 0)]),
    ];
    let world = World::new(model, body, &[&cells]);
    let mut subject = world.subject(&["x", "y"]);
    subject.simulation.input = subject
        .simulation
        .input
        .clone()
        .with_native_kernel_compiler(std::sync::Arc::new(fsl_jit::NativeModelCompiler));
    let root = TestRoot::new();
    let mut ctx = root.exec();
    let system = fsl_eval::simulation::model::ModelSystem::new(subject.simulation, &mut ctx)
        .expect("the checked finite model admits");
    assert!(system
        .prepare_native_successors(&ctx, &mut PreparationMeter)
        .expect("the complete native provider prepares"));

    let layout = system
        .native_state_layout(&ctx, &mut || Ok::<(), std::convert::Infallible>(()))
        .expect("the native packed layout exports");
    let mut predecessor = vec![0; layout.bit_len.div_ceil(8)];
    let receiver = layout
        .objects
        .iter()
        .find(|object| object.identity.key == b"x")
        .expect("receiver x is in the model");
    predecessor[receiver.presence_bit / 8] |= 1 << (receiver.presence_bit % 8);
    let inactive = layout
        .objects
        .iter()
        .find(|object| object.identity.key == b"y")
        .expect("inactive object y is in the model");
    let inactive_field = &inactive.variants[0].fields[0];
    assert_ne!(
        inactive_field.bit_width, 0,
        "fixture has a packed field bit"
    );
    predecessor[inactive_field.bit_offset / 8] |= 1 << (inactive_field.bit_offset % 8);
    let inactive_field_bit = inactive_field.bit_offset;

    let mut sync_ctx = root.exec();
    let mut expected = Vec::new();
    let charged = system
        .native_expand_live(
            fsl_eval::simulation::model::NativeExpansionParent::Packed(&predecessor),
            &mut sync_ctx,
            &mut |candidate, _ctx| {
                expected.push(candidate_identity(candidate));
                Ok(())
            },
        )
        .expect("the actual prepared provider supports the synchronous path")
        .expect("the synchronous walk completes");
    assert_eq!(u64::try_from(expected.len()).unwrap(), charged);
    assert!(!expected.is_empty(), "the fixture has candidate events");
    assert_eq!(
        expected[0].4,
        fsl_eval::simulation::NativeExpansionCandidateDisposition::PreconditionAccepted
    );
    assert!(expected.iter().any(|row| {
        row.4 == fsl_eval::simulation::NativeExpansionCandidateDisposition::PostconditionRejected
    }));
    assert!(expected.iter().any(|row| {
        row.4 == fsl_eval::simulation::NativeExpansionCandidateDisposition::Successor
    }));
    assert!(expected
        .iter()
        .filter_map(|row| row.5.as_ref())
        .all(|post| { post[inactive_field_bit / 8] & (1 << (inactive_field_bit % 8)) == 0 }));

    let mut bounded_ctx = root.exec();
    let bounded_preflight = preflight_cursor(
        &system,
        NativeParentOrdinal(19),
        NativeRowOrdinal(0),
        &predecessor,
        &mut bounded_ctx,
    );
    let mut bounded = system
        .native_expansion_cursor(
            NativeParentOrdinal(19),
            NativeRowOrdinal(0),
            &bounded_preflight,
            &mut bounded_ctx,
        )
        .expect("the bounded cursor is available")
        .expect("the bounded cursor starts");
    let (initial_output, initial_scratch) = match bounded
        .advance_bounded(fsl_eval::simulation::NativeCandidateAdvanceAllowance {
            output_bytes: 0,
            scratch_bytes: 0,
        })
        .expect("the initial pause is not a stop")
    {
        fsl_eval::simulation::NativeCandidateAdvance::Paused {
            required_output_bytes,
            required_scratch_bytes,
        } => (required_output_bytes, required_scratch_bytes),
        other => panic!("zero allowance must pause before the first row: {other:?}"),
    };
    let repeated_initial = bounded
        .advance_bounded(fsl_eval::simulation::NativeCandidateAdvanceAllowance {
            output_bytes: 0,
            scratch_bytes: 0,
        })
        .expect("repeated operation preflight pause stays resumable");
    assert!(matches!(
        repeated_initial,
        fsl_eval::simulation::NativeCandidateAdvance::Paused {
            required_output_bytes,
            required_scratch_bytes,
        } if required_output_bytes == initial_output && required_scratch_bytes == initial_scratch
    ));
    assert!(initial_output > 0 && initial_scratch > 0);
    drop(bounded);

    let mut charged_ctx = root.exec();
    let charged_preflight = preflight_cursor(
        &system,
        NativeParentOrdinal(19),
        NativeRowOrdinal(0),
        &predecessor,
        &mut charged_ctx,
    );
    let mut charged = system
        .native_expansion_cursor(
            NativeParentOrdinal(19),
            NativeRowOrdinal(0),
            &charged_preflight,
            &mut charged_ctx,
        )
        .expect("the charged cursor is available")
        .expect("the charged cursor starts");
    let first = charged
        .next_candidate()
        .expect("the first row has no provider stop")
        .expect("the first row exists");
    assert_eq!(first.ordinal.0, 0);
    assert_eq!(
        first.disposition,
        fsl_eval::simulation::NativeExpansionCandidateDisposition::PreconditionAccepted
    );
    let second = charged
        .advance_bounded(fsl_eval::simulation::NativeCandidateAdvanceAllowance {
            output_bytes: u64::MAX,
            scratch_bytes: u64::MAX,
        })
        .expect("the first frame continuation succeeds");
    assert!(matches!(
        second,
        fsl_eval::simulation::NativeCandidateAdvance::Candidate { candidate, .. }
            if candidate.ordinal.0 == 1
    ));
    let pause = fsl_eval::simulation::NativeCandidateAdvanceAllowance {
        output_bytes: 0,
        scratch_bytes: 0,
    };
    let first_pause = charged
        .advance_bounded(pause)
        .expect("the next row pauses without stopping");
    let repeated_pause = charged
        .advance_bounded(pause)
        .expect("repeated pause stays resumable");
    let (required_output_bytes, required_scratch_bytes) = match (&first_pause, &repeated_pause) {
        (
            fsl_eval::simulation::NativeCandidateAdvance::Paused {
                required_output_bytes: first_output,
                required_scratch_bytes: first_scratch,
            },
            fsl_eval::simulation::NativeCandidateAdvance::Paused {
                required_output_bytes: repeated_output,
                required_scratch_bytes: repeated_scratch,
            },
        ) => {
            assert_eq!(first_output, repeated_output);
            assert_eq!(first_scratch, repeated_scratch);
            (*first_output, *first_scratch)
        }
        _ => panic!("both polls must pause at the same pending candidate"),
    };
    let resumed = charged
        .advance_bounded(fsl_eval::simulation::NativeCandidateAdvanceAllowance {
            output_bytes: required_output_bytes,
            scratch_bytes: required_scratch_bytes,
        })
        .expect("the retained candidate resumes");
    assert!(matches!(
        resumed,
        fsl_eval::simulation::NativeCandidateAdvance::Candidate { candidate, .. }
            if candidate.ordinal.0 == 2
    ));

    let mut key_ctx = root.exec();
    let key_preflight = preflight_cursor(
        &system,
        NativeParentOrdinal(20),
        NativeRowOrdinal(0),
        &predecessor,
        &mut key_ctx,
    );
    let mut key_cursor = system
        .native_expansion_cursor(
            NativeParentOrdinal(20),
            NativeRowOrdinal(0),
            &key_preflight,
            &mut key_ctx,
        )
        .expect("the key cursor is available")
        .expect("the key cursor starts");
    let emitted_successor = loop {
        let candidate = key_cursor
            .next_candidate()
            .expect("the candidate-backed key fixture has no stop")
            .expect("the fixture emits a successor");
        if candidate.disposition
            == fsl_eval::simulation::NativeExpansionCandidateDisposition::Successor
        {
            break candidate;
        }
    };
    drop(key_cursor);
    let recomputed_key = system
        .native_transition_key_for_candidate(&emitted_successor, &mut key_ctx)
        .expect("the real candidate descriptor encodes canonically");
    assert!(emitted_successor.transition_key.is_none());
    // Only x is live in the synthetic predecessor. Compare the selected
    // descriptor with the ordinary evaluator's x transition, independently
    // of the inactive y slot and the provider's candidate enumeration.
    let reference = fsl_eval::simulation::model::ModelSystem::new(
        world.subject(&["x", "y"]).simulation,
        &mut key_ctx,
    )
    .unwrap();
    let initial = &reference.initial_states(&key_ctx).unwrap()[0];
    let ordinary = reference.successors(initial, &mut key_ctx).unwrap();
    let (label, _) = ordinary
        .successors
        .iter()
        .find(|(_, state)| world.value(state, "x", "f0") == 1)
        .expect("the reference operation on x is enabled");
    assert_eq!(
        recomputed_key,
        reference.shared_transition_key(label).unwrap()
    );

    for split in 0..=expected.len() {
        let mut cursor_ctx = root.exec();
        let cursor_preflight = preflight_cursor(
            &system,
            NativeParentOrdinal(17),
            NativeRowOrdinal(0),
            &predecessor,
            &mut cursor_ctx,
        );
        let mut cursor = system
            .native_expansion_cursor(
                NativeParentOrdinal(17),
                NativeRowOrdinal(0),
                &cursor_preflight,
                &mut cursor_ctx,
            )
            .expect("the actual prepared provider supports the retained cursor")
            .expect("the retained cursor starts");
        let mut actual = Vec::new();
        for _ in 0..split {
            let candidate = cursor
                .next_candidate()
                .expect("the prefix has no provider stop")
                .expect("the prefix candidate exists");
            assert_eq!(candidate.parent, NativeParentOrdinal(17));
            assert_eq!(
                candidate.global_ordinal,
                NativeRowOrdinal(candidate.ordinal.0)
            );
            actual.push(candidate_identity(candidate));
        }
        while let Some(candidate) = cursor
            .next_candidate()
            .expect("the suffix has no provider stop")
        {
            assert_eq!(candidate.parent, NativeParentOrdinal(17));
            assert_eq!(
                candidate.global_ordinal,
                NativeRowOrdinal(candidate.ordinal.0)
            );
            actual.push(candidate_identity(candidate));
        }
        assert_eq!(actual, expected, "cursor split after candidate {split}");
    }
    let cancel = filament_exact::Cancel::new();
    cancel.cancel(filament_exact::CancelCause::Requested);
    let stopped_root = TestRoot::with_cancel(&cancel);
    let mut sync_stop_ctx = stopped_root.exec();
    let synchronous_stop = system
        .native_expand_live(
            fsl_eval::simulation::model::NativeExpansionParent::Packed(&predecessor),
            &mut sync_stop_ctx,
            &mut |_candidate, _ctx| Ok(()),
        )
        .expect("the prepared provider supports the synchronous path")
        .expect_err("the deterministic route cancellation stops the walk");
    assert!(matches!(
        synchronous_stop,
        fsl_eval::simulation::NativeExpansionError::Semantic(_)
    ));

    let mut cursor_stop_ctx = stopped_root.exec();
    let stop_preflight = preflight_cursor(
        &system,
        NativeParentOrdinal(17),
        NativeRowOrdinal(90),
        &predecessor,
        &mut cursor_stop_ctx,
    );
    let mut cursor = system
        .native_expansion_cursor(
            NativeParentOrdinal(17),
            NativeRowOrdinal(90),
            &stop_preflight,
            &mut cursor_stop_ctx,
        )
        .expect("the prepared provider supports the retained cursor")
        .expect("the cursor can open before observing cancellation");
    let cursor_stop = match cursor.next_candidate() {
        Err(stop) => stop,
        Ok(_) => panic!("the deterministic route cancellation stops the cursor"),
    };
    assert_eq!(cursor_stop.parent, NativeParentOrdinal(17));
    assert!(matches!(
        cursor_stop.error,
        fsl_eval::simulation::NativeExpansionError::Semantic(_)
    ));
}

#[test]
#[trace("FR-1070-AC-1")]
fn prepared_cursor_preserves_multi_parent_order_across_empty_parent() {
    let model = Model {
        package: "test/native-cursor-parent-range",
        alias: "M",
        object: "Cell",
        population: "Cells",
        symmetric: false,
        fields: vec![Field {
            name: "f0",
            range: Some((0, 1)),
        }],
        operations: vec![Operation {
            name: "step",
            modifies: &["f0"],
        }],
    };
    let body = concat!(
        "pre CanStep using v on M::Cell::step { self.f0 = 0 }\n",
        "post Step using v on M::Cell::step { pre(self.f0) = 0 and self.f0 = 1 }\n",
    );
    let cells: [Object<'_>; 2] = [("x", &[("f0", 0)]), ("y", &[("f0", 0)])];
    let world = World::new(model, body, &[&cells]);
    let mut subject = world.subject(&["x", "y"]);
    subject.simulation.input = subject
        .simulation
        .input
        .clone()
        .with_native_kernel_compiler(std::sync::Arc::new(fsl_jit::NativeModelCompiler));
    let root = TestRoot::new();
    let mut setup_ctx = root.exec();
    let system = fsl_eval::simulation::model::ModelSystem::new(subject.simulation, &mut setup_ctx)
        .expect("the checked finite model admits");
    assert!(system
        .prepare_native_successors(&setup_ctx, &mut PreparationMeter)
        .expect("the complete native provider prepares"));
    let root_state = system
        .generated_initial()
        .pull(&setup_ctx)
        .expect("the generated root is admitted")
        .expect("the singleton fixture has one root");
    let strict_layout_ctx = fsl_replay_spine::route::route_ctx(
        root.bounds(),
        filament_eval::StorageLimits {
            pending_bytes: crate::route::STORAGE_BYTES,
            builder_bytes: 0,
        },
    );
    let strict_layout_failure = system
        .native_packed_layout(&strict_layout_ctx)
        .and_then(|layout| {
            layout
                .expect("the finite state has a native packed layout")
                .pack_strict(
                    root_state.state(),
                    strict_layout_ctx.bounds(),
                    strict_layout_ctx.builder(),
                )
                .map_err(ExpansionFailure::from_stop)
        })
        .err()
        .expect("strict packing preserves the native layout storage failure");
    assert!(matches!(
        strict_layout_failure,
        ExpansionFailure::Stopped(stop)
            if stop.cause == fsl_foundation::stop_record::StopCause::StorageLimit
    ));
    let layout = system
        .native_state_layout(&setup_ctx, &mut || Ok::<(), std::convert::Infallible>(()))
        .expect("the native packed layout exports");
    let packed_view = layout
        .packed_view_metered(&mut || Ok::<(), std::convert::Infallible>(()), &mut |_| {
            Ok::<(), std::convert::Infallible>(())
        })
        .expect("the shared packed-layout view is metered before projection");
    assert!(
        packed_view.row_stride_bytes > packed_view.logical_byte_len,
        "the fixture layout has padded bytes after its non-byte-aligned logical row"
    );

    let packed_parent = |keys: &[&[u8]]| {
        let mut bytes = vec![0; layout.bit_len.div_ceil(8)];
        for key in keys {
            let object = layout
                .objects
                .iter()
                .find(|object| object.identity.key == *key)
                .expect("the parent object is in the model");
            bytes[object.presence_bit / 8] |= 1 << (object.presence_bit % 8);
        }
        bytes
    };
    let packed_rejected_parent = || {
        let mut bytes = packed_parent(&[b"x"]);
        let object = layout
            .objects
            .iter()
            .find(|object| object.identity.key == b"x")
            .expect("the first parent object is in the model");
        let field = &object.variants[0].fields[0];
        assert_eq!(field.bit_width, 1, "the bounded 0..1 field uses one bit");
        bytes[field.bit_offset / 8] |= 1 << (field.bit_offset % 8);
        bytes
    };
    let parents = fsl_eval::simulation::NativeParentRange::new(vec![
        fsl_eval::simulation::NativePackedParentRow {
            ordinal: NativeParentOrdinal(31),
            packed_state: packed_rejected_parent(),
        },
        fsl_eval::simulation::NativePackedParentRow {
            ordinal: NativeParentOrdinal(32),
            packed_state: vec![0; layout.bit_len.div_ceil(8)],
        },
        fsl_eval::simulation::NativePackedParentRow {
            ordinal: NativeParentOrdinal(33),
            packed_state: packed_parent(&[b"x", b"y"]),
        },
    ])
    .expect("parent ordinals are strictly increasing");
    type RangeCandidate = (
        NativeParentOrdinal,
        u128,
        NativeRowOrdinal,
        CandidateIdentity,
    );
    let mut expected = Vec::<RangeCandidate>::new();
    let mut next_global = 0_u128;
    let mut parent_counts = Vec::new();

    for parent in parents.rows() {
        let mut synchronous_ctx = root.exec();
        let mut synchronous = Vec::<RangeCandidate>::new();
        let charged = system
            .native_expand_live(
                fsl_eval::simulation::model::NativeExpansionParent::Packed(&parent.packed_state),
                &mut synchronous_ctx,
                &mut |candidate, _ctx| {
                    let global = next_global
                        .checked_add(candidate.ordinal.0)
                        .expect("the parent range global ordinal fits");
                    synchronous.push((
                        parent.ordinal,
                        candidate.ordinal.0,
                        NativeRowOrdinal(global),
                        candidate_identity(candidate),
                    ));
                    Ok(())
                },
            )
            .expect("the actual prepared provider supports synchronous expansion")
            .expect("the synchronous parent expansion completes");
        assert_eq!(u64::try_from(synchronous.len()).unwrap(), charged);
        parent_counts.push(synchronous.len());
        expected.extend(synchronous);
        next_global = next_global
            .checked_add(charged.into())
            .expect("the parent range global ordinal fits");
    }

    assert_eq!(parent_counts[0], 1, "the first parent emits one candidate");
    assert_eq!(parent_counts[1], 0, "the absent parent emits no candidates");
    assert!(
        parent_counts[2] >= 2,
        "the final parent has multiple candidates for its local limit stop"
    );
    assert_eq!(
        expected[0].3 .4,
        fsl_eval::simulation::NativeExpansionCandidateDisposition::PreconditionRejected
    );
    assert_eq!(
        next_global,
        parent_counts[0] as u128 + parent_counts[2] as u128,
        "the empty parent consumes no global candidate ordinals"
    );

    let mut actual = Vec::<RangeCandidate>::new();
    let mut terminal_parents = Vec::new();
    let mut range_ctx = root.exec();
    let page_limit = fsl_eval::simulation::NativeCandidateRange::new(
        std::num::NonZeroUsize::new(1).expect("one is a nonzero page size"),
    );
    let summary = system
        .native_expand_range(&parents, page_limit, &mut range_ctx, &mut |page| {
            assert!(page.events.len() <= 1, "each page respects its row limit");
            if page.terminal {
                terminal_parents.push(page.parent);
            }
            for event in page.events {
                match event {
                    fsl_eval::simulation::NativeExpansionPageEvent::Candidate(candidate) => {
                        assert_eq!(candidate.parent, page.parent);
                        actual.push((
                            page.parent,
                            candidate.ordinal.0,
                            candidate.global_ordinal,
                            candidate_identity(candidate),
                        ));
                    }
                    fsl_eval::simulation::NativeExpansionPageEvent::Invariant(_) => {
                        panic!("the fixture has no invariant events")
                    }
                }
            }
            Ok::<(), std::convert::Infallible>(())
        })
        .expect("the actual prepared provider supports ordered parent ranges")
        .expect("the complete ordered parent range succeeds");
    assert_eq!(actual, expected, "range order and global ordinals match");
    assert_eq!(
        terminal_parents,
        vec![
            NativeParentOrdinal(31),
            NativeParentOrdinal(32),
            NativeParentOrdinal(33)
        ]
    );
    assert_eq!(summary.parents, 3);
    assert_eq!(summary.candidates, expected.len() as u128);
    assert_eq!(summary.charged, expected.len() as u128);
    assert_eq!(summary.pages, expected.len() as u128 + 3);

    use fsl_eval::simulation::runtime_contract::RowLayout;
    let layout = system.packed_layout(&setup_ctx).unwrap().unwrap();
    let row_schema = layout.row_schema();
    let mut row_arena = fsl_eval::simulation::ModelRowArena::try_new()
        .expect("the stored-parent fixture row arena allocates");
    let stored_ids = parents
        .rows()
        .iter()
        .map(|parent| {
            let padded = packed_view
                .pad_logical_row(&parent.packed_state)
                .expect("the logical fixture row pads to the declared stride");
            row_arena
                .intern(layout.validate(&padded).unwrap())
                .expect("the packed parent is interned without changing its bytes")
        })
        .collect::<Vec<_>>();
    let stored_rows = parents
        .rows()
        .iter()
        .zip(&stored_ids)
        .map(|(parent, row)| {
            fsl_eval::simulation::NativeStoredParentRow::product_test_raw(
                &system,
                parent.ordinal,
                row,
            )
        })
        .collect::<Vec<_>>();
    let mut stored_range = fsl_eval::simulation::NativeStoredParentRange::new(
        &system,
        &row_arena,
        &stored_rows,
        &setup_ctx,
        &mut || Ok::<(), std::convert::Infallible>(()),
        NativeRowOrdinal(0),
    )
    .expect("stored parent ordinals are strictly increasing");
    let mut stored_range_ctx = root.exec();
    let mut stored_actual = Vec::<RangeCandidate>::new();
    loop {
        let global_before = stored_range.next_global_ordinal();
        let mut session =
            match stored_range.start_next_parent(&mut stored_range_ctx, u64::MAX, u64::MAX) {
                Ok(fsl_eval::simulation::NativeStoredParentSessionStart::Ready(session)) => session,
                Ok(fsl_eval::simulation::NativeStoredParentSessionStart::Complete) => break,
                Ok(fsl_eval::simulation::NativeStoredParentSessionStart::Paused { .. }) => {
                    panic!("unbounded stored-parent preflight does not pause")
                }
                Err(error) => panic!("the stored parent starts without error: {error:?}"),
            };

        let (paused, paused_custody) = session.next_page(1, u64::MAX, 0).into_parts();
        assert!(paused_custody.is_none(), "raw stored rows have no sidecar");
        assert!(
            matches!(
                paused.state,
                fsl_eval::simulation::NativeExpansionPageState::Paused { .. }
            ),
            "zero scratch allowance pauses before advancing the retained cursor"
        );
        assert_eq!(
            paused.next_local_ordinal,
            fsl_eval::simulation::NativeExpansionOrdinal(0),
            "a bounded pause leaves the parent-local ordinal unchanged"
        );
        assert_eq!(
            paused.next_global_ordinal, global_before,
            "a bounded pause leaves the range-global ordinal unchanged"
        );

        let mut output_cap = 1_000_000;
        let mut scratch_cap = 1_000_000;
        let (mut page, mut page_custody) =
            session.next_page(1, output_cap, scratch_cap).into_parts();
        loop {
            assert!(page_custody.is_none(), "raw stored rows have no sidecar");
            assert!(page.events.len() <= 1, "stored pages respect the row limit");
            for event in page.events {
                match event {
                    fsl_eval::simulation::NativeExpansionPageEvent::Candidate(candidate) => {
                        stored_actual.push((
                            candidate.parent,
                            candidate.ordinal.0,
                            candidate.global_ordinal,
                            candidate_identity(candidate),
                        ));
                    }
                    fsl_eval::simulation::NativeExpansionPageEvent::Invariant(_) => {
                        panic!("the fixture has no invariant events")
                    }
                }
            }
            match page.state {
                fsl_eval::simulation::NativeExpansionPageState::Complete => {
                    assert!(page.output_bytes <= output_cap);
                    assert!(page.scratch_bytes <= scratch_cap);
                    break;
                }
                fsl_eval::simulation::NativeExpansionPageState::More => {
                    assert!(page.output_bytes <= output_cap);
                    assert!(page.scratch_bytes <= scratch_cap);
                    (page, page_custody) =
                        session.next_page(1, output_cap, scratch_cap).into_parts();
                }
                fsl_eval::simulation::NativeExpansionPageState::Paused {
                    required_output_bytes,
                    required_scratch_bytes,
                    ..
                } => {
                    let next_output_cap = output_cap.max(required_output_bytes);
                    let next_scratch_cap = scratch_cap.max(required_scratch_bytes);
                    assert!(
                        next_output_cap > output_cap || next_scratch_cap > scratch_cap,
                        "a reported page pause gives a larger retry bound"
                    );
                    output_cap = next_output_cap;
                    scratch_cap = next_scratch_cap;
                    (page, page_custody) =
                        session.next_page(1, output_cap, scratch_cap).into_parts();
                }
                other => panic!("the stored parent completes without a stop: {other:?}"),
            }
        }
    }
    assert!(stored_range.is_complete());
    assert_eq!(
        stored_actual, expected,
        "row-backed pages preserve candidate identity, order, and global ordinals"
    );

    let mut wrong_owner_arena = fsl_eval::simulation::ModelRowArena::try_new()
        .expect("the wrong-owner fixture arena allocates");
    let wrong_owner_padded = packed_view
        .pad_logical_row(&parents.rows()[0].packed_state)
        .expect("the wrong-owner fixture row pads");
    let wrong_owner_id = wrong_owner_arena
        .intern(layout.validate(&wrong_owner_padded).unwrap())
        .expect("the wrong-owner row is interned");
    let wrong_owner_rows = [
        fsl_eval::simulation::NativeStoredParentRow::product_test_raw(
            &system,
            parents.rows()[0].ordinal,
            &wrong_owner_id,
        ),
    ];
    let mut wrong_owner_range = fsl_eval::simulation::NativeStoredParentRange::new(
        &system,
        &row_arena,
        &wrong_owner_rows,
        &setup_ctx,
        &mut || Ok::<(), std::convert::Infallible>(()),
        NativeRowOrdinal(0),
    )
    .expect("a single stored parent has a valid ordinal");
    let mut wrong_owner_ctx = root.exec();
    match wrong_owner_range.start_next_parent(&mut wrong_owner_ctx, u64::MAX, u64::MAX) {
        Err(fsl_eval::simulation::NativeStoredParentStartError::RowStorage {
            error: fsl_eval::simulation::ModelRowError::WrongOwner,
            ..
        }) => {}
        Ok(_) => panic!("the wrong-owner row must be rejected by its arena"),
        Err(other) => panic!("the row arena returns the exact wrong-owner error: {other:?}"),
    }

    let mut nonzero_padding = packed_view
        .pad_logical_row(&parents.rows()[0].packed_state)
        .expect("the malformed-row fixture first pads correctly");
    nonzero_padding[packed_view.logical_byte_len] = 1;
    let error = fsl_eval::simulation::runtime_contract::RowRef::try_from_bytes(
        &nonzero_padding,
        row_schema,
    )
    .unwrap_err();
    assert_eq!(
        fsl_eval::simulation::ModelRowError::from(error),
        fsl_eval::simulation::ModelRowError::NonCanonicalPadding
    );
}

#[trace("FR-1070-AC-1")]
#[test]
fn prepared_range_reports_both_violations_only_on_their_own_parent() {
    use fsl_eval::simulation::{
        model::{ModelFinding, ModelSystem},
        ModelRowArena, NativeExpansionCandidateDisposition, NativeExpansionPageState,
        NativeStoredParentSessionStart, TransitionSystem,
    };
    let model = Model {
        package: "test/native-parent-findings",
        alias: "M",
        object: "Cell",
        population: "Cells",
        symmetric: false,
        fields: vec![Field {
            name: "choice",
            range: Some((0, 2)),
        }],
        operations: vec![Operation {
            name: "choose",
            modifies: &["choice"],
        }],
    };
    let cells: [Object<'_>; 1] = [("x", &[("choice", 0)])];
    let world = World::new(
        model,
        concat!(
            "post Filter using v on M::Cell::choose { not (self.choice = 1) }\n",
            "invariant OnlyZero using v on M::Cell at current { self.choice = 0 }\n",
            "invariant UnderTwo using v on M::Cell at current { self.choice < 2 }\n",
        ),
        &[&cells],
    );
    let root = TestRoot::new();
    let mut ctx = root.exec();
    let mut input = world.subject(&["x"]).simulation;
    input.input = input
        .input
        .clone()
        .with_native_kernel_compiler(std::sync::Arc::new(fsl_jit::NativeModelCompiler));
    let system = ModelSystem::new(input, &mut ctx).unwrap();
    let initial = &system.initial_states(&ctx).unwrap()[0];
    let reference = system.successors(initial, &mut ctx).unwrap();
    assert!(reference.findings.is_empty());
    assert_eq!(reference.successors.len(), 2);
    let (_, bad) = reference
        .successors
        .iter()
        .find(|(_, state)| world.value(state, "x", "choice") == 2)
        .unwrap();
    let reached = system.successors(bad, &mut ctx).unwrap();
    let names = reached
        .findings
        .iter()
        .map(|finding| match finding {
            ModelFinding::InvariantViolated {
                clause,
                self_object,
                ..
            } => {
                assert_eq!(self_object.object().as_str(), "x");
                clause.as_str()
            }
            other => panic!("unexpected reference finding: {other:?}"),
        })
        .collect::<Vec<_>>();
    assert_eq!(names, ["OnlyZero", "UnderTwo"]);
    assert!(system
        .prepare_native_successors(&ctx, &mut PreparationMeter)
        .unwrap());
    let mut arena = ModelRowArena::try_new().unwrap();
    let rows = [(5, initial), (6, bad)].map(|(ordinal, state)| {
        NativeStoredParentRow::from_model_state(
            NativeParentOrdinal(ordinal),
            &mut arena,
            &system,
            state,
            &ctx,
            &mut || Ok::<(), std::convert::Infallible>(()),
        )
        .unwrap()
    });
    for limit in [1, 16] {
        let mut range = new_stored_parent_range(&system, &arena, &rows, &ctx, NativeRowOrdinal(41));
        for (ordinal, expected) in [(5, &reference), (6, &reached)] {
            let mut run = root.exec();
            let NativeStoredParentSessionStart::Ready(mut session) = range
                .start_next_parent(&mut run, u64::MAX, u64::MAX)
                .unwrap()
            else {
                panic!("expected retained parent {ordinal}");
            };
            let mut observed = Vec::new();
            let mut successors = 0;
            loop {
                let (page, _) = session.next_page(limit, u64::MAX, u64::MAX).into_parts();
                assert_eq!(page.parent, NativeParentOrdinal(ordinal));
                for event in page.events {
                    match event {
                        NativeExpansionPageEvent::Invariant(outcome) => {
                            assert_eq!(outcome.object, Some(0));
                            observed.push((outcome.invariant, outcome.violated));
                        }
                        NativeExpansionPageEvent::Candidate(candidate) => {
                            assert_eq!(observed.len(), 2);
                            assert!(candidate.invariants.is_empty());
                            if candidate.disposition
                                == NativeExpansionCandidateDisposition::Successor
                            {
                                successors += 1;
                            }
                        }
                    }
                }
                match page.state {
                    NativeExpansionPageState::More => continue,
                    NativeExpansionPageState::Complete => break,
                    state => panic!("unexpected page state: {state:?}"),
                }
            }
            assert_eq!(successors, expected.successors.len());
            assert_eq!(observed, [(0, ordinal == 6), (1, ordinal == 6)]);
            assert_eq!(
                observed.iter().filter(|(_, violated)| *violated).count(),
                expected.findings.len()
            );
        }
        assert!(range.is_complete());
    }
}

#[trace("FR-1070-AC-1")]
#[test]
fn stored_session_emits_no_postcondition_candidates_with_write_and_invariant_events() {
    let model = Model {
        package: "test/native-stored-event-contract",
        alias: "M",
        object: "Cell",
        population: "Cells",
        symmetric: false,
        fields: vec![Field {
            name: "f0",
            range: Some((0, 1)),
        }],
        operations: vec![Operation {
            name: "step",
            modifies: &["f0"],
        }],
    };
    let body = "invariant Safe using v on M::Cell at current { self.f0 <= 1 }\n";
    let cells: [Object<'_>; 1] = [("x", &[("f0", 0)])];
    let world = World::new(model, body, &[&cells]);
    let root = TestRoot::new();
    let mut setup_ctx = root.exec();
    let mut rebound = world.subject(&["x"]);
    rebound.simulation.input = rebound
        .simulation
        .input
        .clone()
        .with_native_kernel_compiler(std::sync::Arc::new(RebindingCompiler));
    let foreign_system =
        fsl_eval::simulation::model::ModelSystem::new(rebound.simulation, &mut setup_ctx)
            .expect("the checked input admits before compilation");
    assert!(
        matches!(
            foreign_system.prepare_native_successors(&setup_ctx, &mut PreparationMeter),
            Err(fsl_eval::simulation::NativeModelPreparationError::Compile(
                fsl_eval::simulation::NativeKernelCompileError::MalformedIr
            ))
        ),
        "a structurally identical second IR owner must not be installed"
    );
    let mut subject = world.subject(&["x"]);
    subject.simulation.input = subject
        .simulation
        .input
        .clone()
        .with_native_kernel_compiler(std::sync::Arc::new(fsl_jit::NativeModelCompiler));
    let system = fsl_eval::simulation::model::ModelSystem::new(subject.simulation, &mut setup_ctx)
        .expect("the checked finite model admits");
    assert!(system
        .prepare_native_successors(&setup_ctx, &mut PreparationMeter)
        .expect("the complete native provider prepares"));
    let layout = system
        .native_state_layout(&setup_ctx, &mut || Ok::<(), std::convert::Infallible>(()))
        .expect("the native packed layout exports");
    let packed_view = layout
        .packed_view_metered(&mut || Ok::<(), std::convert::Infallible>(()), &mut |_| {
            Ok::<(), std::convert::Infallible>(())
        })
        .expect("the shared packed-layout view is metered before projection");
    let mut parent = vec![0; layout.bit_len.div_ceil(8)];
    let object = layout
        .objects
        .iter()
        .find(|object| object.identity.key == b"x")
        .expect("the parent object is in the model");
    parent[object.presence_bit / 8] |= 1 << (object.presence_bit % 8);

    let mut arena = fsl_eval::simulation::ModelRowArena::try_new()
        .expect("the event-contract row arena allocates");
    let padded = packed_view
        .pad_logical_row(&parent)
        .expect("the parent row pads to the shared stride");
    let row = arena
        .intern(
            fsl_eval::simulation::runtime_contract::RowLayout::validate(
                &*system.packed_layout(&setup_ctx).unwrap().unwrap(),
                &padded,
            )
            .unwrap(),
        )
        .expect("the packed parent is interned");
    let rows = [
        fsl_eval::simulation::NativeStoredParentRow::product_test_raw(
            &system,
            NativeParentOrdinal(41),
            &row,
        ),
    ];
    let mut range = fsl_eval::simulation::NativeStoredParentRange::new(
        &system,
        &arena,
        &rows,
        &setup_ctx,
        &mut || Ok::<(), std::convert::Infallible>(()),
        NativeRowOrdinal(700),
    )
    .expect("the single stored parent has a valid order");
    let mut run_ctx = root.exec();
    let mut session = match range.start_next_parent(&mut run_ctx, u64::MAX, u64::MAX) {
        Ok(fsl_eval::simulation::NativeStoredParentSessionStart::Ready(session)) => session,
        Ok(fsl_eval::simulation::NativeStoredParentSessionStart::Complete) => {
            panic!("the nonempty stored-parent range is not complete")
        }
        Ok(fsl_eval::simulation::NativeStoredParentSessionStart::Paused { .. }) => {
            panic!("unbounded stored-parent preflight does not pause")
        }
        Err(error) => panic!("the stored parent opens its retained session: {error:?}"),
    };

    let mut events = Vec::new();
    let mut pages = Vec::new();
    loop {
        let stored = session.next_page(1, u64::MAX, u64::MAX);
        let complete = matches!(
            stored.state,
            fsl_eval::simulation::NativeExpansionPageState::Complete
        );
        assert!(
            complete
                || matches!(
                    stored.state,
                    fsl_eval::simulation::NativeExpansionPageState::More
                ),
            "unexpected page state {:?}",
            stored.state
        );
        pages.push(stored);
        if complete {
            break;
        }
    }
    drop(session);
    assert!(range.is_complete());
    for stored in pages {
        for event in &stored.events {
            let NativeExpansionPageEvent::Candidate(candidate) = event else {
                continue;
            };
            if candidate.disposition
                != fsl_eval::simulation::NativeExpansionCandidateDisposition::Successor
            {
                continue;
            }
            use fsl_eval::simulation::NativePostKeyOutcome;
            let projected = stored.post_key(&system, candidate, &setup_ctx).unwrap();
            let key = match projected {
                NativePostKeyOutcome::Encoded(key) | NativePostKeyOutcome::Projected(key) => key,
                error => panic!("finite integer row should encode: {error:?}"),
            };
            assert_eq!(key.candidate().global_ordinal, candidate.global_ordinal);
            let adopted = stored
                .adopt_successor(candidate, &key, None, NativeParentOrdinal(42), &mut arena)
                .unwrap();
            arena
                .with_row(adopted.row(), |row| {
                    assert_eq!(
                        &row[..parent.len()],
                        candidate.post_state.as_deref().unwrap()
                    );
                })
                .unwrap();
            let mut foreign = fsl_eval::simulation::ModelRowArena::new();
            assert!(matches!(
                stored.adopt_successor(
                    candidate,
                    &key,
                    None,
                    NativeParentOrdinal(42),
                    &mut foreign,
                ),
                Err(fsl_eval::simulation::NativeAdoptionError::Row(
                    fsl_eval::simulation::ModelRowError::WrongOwner
                ))
            ));
        }
        let (page, custody) = stored.into_parts();
        assert!(custody.is_none(), "raw stored rows have no sidecar");
        assert!(
            page.events.len() <= 1,
            "each page respects its event-row bound"
        );
        events.extend(page.events);
        match page.state {
            fsl_eval::simulation::NativeExpansionPageState::Complete => break,
            fsl_eval::simulation::NativeExpansionPageState::More => {}
            other => panic!("the no-postcondition stream completes: {other:?}"),
        }
    }

    let mut event_order = Vec::new();
    let mut candidate_ordinals = Vec::new();
    let mut successors = Vec::new();
    for event in events {
        match event {
            fsl_eval::simulation::NativeExpansionPageEvent::Invariant(outcome) => {
                event_order.push("invariant");
                assert_eq!(outcome.invariant, 0);
                assert_eq!(outcome.object, Some(0));
                assert!(!outcome.violated);
            }
            fsl_eval::simulation::NativeExpansionPageEvent::Candidate(candidate) => {
                event_order.push(match candidate.disposition {
                    fsl_eval::simulation::NativeExpansionCandidateDisposition::PreconditionAccepted => {
                        "precondition"
                    }
                    fsl_eval::simulation::NativeExpansionCandidateDisposition::Successor => {
                        "successor"
                    }
                    other => panic!("the operation emits only accepted invocations and successors: {other:?}"),
                });
                assert!(candidate
                    .model
                    .operations
                    .get(candidate.operation as usize)
                    .expect("the emitted operation is in its model")
                    .postconditions
                    .is_empty());
                assert_eq!(candidate.parent, NativeParentOrdinal(41));
                assert_eq!(candidate.global_ordinal.0, 700 + candidate.ordinal.0);
                candidate_ordinals.push(candidate.ordinal.0);
                match candidate.disposition {
                    fsl_eval::simulation::NativeExpansionCandidateDisposition::PreconditionAccepted => {
                        assert!(candidate.post_state.is_none());
                        assert!(candidate.writes.is_empty());
                    }
                    fsl_eval::simulation::NativeExpansionCandidateDisposition::Successor => {
                        assert!(candidate.post_state.is_some());
                        assert_eq!(candidate.writes.len(), 1);
                        assert_eq!(candidate.writes[0].object, 0);
                        assert_eq!(candidate.writes[0].field, 0);
                        assert!(candidate.transition_key.is_none());
                        successors.push(candidate);
                    }
                    other => panic!("the operation emits only accepted invocations and successors: {other:?}"),
                }
            }
        }
    }
    assert_eq!(
        event_order,
        ["invariant", "precondition", "successor", "successor"],
        "the invariant, invocation and frame events retain their order"
    );
    assert_eq!(
        successors.len(),
        2,
        "both no-postcondition frame candidates emit"
    );
    assert_eq!(candidate_ordinals, [0, 1, 2]);
    assert_eq!(successors[0].ordinal.0, 1);
    assert_eq!(successors[1].ordinal.0, 2);
}

#[test]
#[trace("FR-1070-AC-1", "FR-226-AC-13", "FR-1097-AC-8")]
fn stored_session_pages_preserve_reference_origin_custody_and_write_order() {
    use filament_semantic_value::checking::{CheckMode, CheckingLimits};
    use fsl_engine_kernel::model_check::runtime_contract::{CandidateDiscovery, Insertion};
    use fsl_engine_kernel::model_check::store::ExactStateStore;
    use fsl_eval::simulation::model::{
        ExpansionLimits, ModelCheckInput, ModelSimulationRequest, ModelSystem, PopulationUniverse,
        SubjectRunLimits,
    };
    use fsl_semantics::check::PackageDeclarations;
    use fsl_semantics::model::accounting::ModelNormalizationLimits;
    use fsl_semantics::model::observation::{DocumentRef, ObservationLimits};
    use std::collections::BTreeMap;

    let root = TestRoot::new();
    let mut setup_ctx = root.exec();
    let mut model: serde_json::Value = serde_json::from_slice(include_bytes!(
        "../../../examples/config-version/model.semantic-ir.json"
    ))
    .expect("reference-bearing model JSON");
    let config_version = model["types"]
        .as_array_mut()
        .expect("model types")
        .iter_mut()
        .find(|object| object["identity"] == "ix://example/config-version/ConfigVersion")
        .expect("reference-bearing object type");
    for operation in config_version["operations"]
        .as_array_mut()
        .expect("model operations")
    {
        let operation = operation.as_object_mut().expect("operation object");
        let _ = operation.remove("returns");
        operation["frame"]["modifies"] = serde_json::Value::Array(vec![serde_json::Value::String(
            "ix://example/config-version/ConfigVersion/parent".to_owned(),
        )]);
    }
    let operations = config_version["operations"].as_array_mut().unwrap();
    let mut idle = operations[0].clone();
    idle["identity"] = "ix://example/config-version/ConfigVersion/idle".into();
    idle["name"] = "idle".into();
    idle["frame"]["modifies"] = serde_json::json!([]);
    operations.push(idle);
    let model_bytes = serde_json::to_vec(&model).expect("model with bounded finite operation");
    let models = fsl_model_intake::package_input(
        [model_bytes.as_slice()],
        setup_ctx.bounds(),
        setup_ctx.builder(),
    )
    .expect("original reference-bearing model");
    let parser = fsl_cst::ParserContext::new();
    let text = r#"language "ix:native" edition "1-draft";
profile v = "filament.value.complete/v1";
profile p = "filament.protocol.finite-global/v1";
model M = "example/config-version";
protocol Flow using p over (input: Reference<M::ConfigVersion>) on origin {
  role Observer on M::ConfigVersion;
  run sequence Main { check Ready using v { true }; }
  finish End as (finished: Boolean) { true };
}
"#;
    let parsed = fsl_cst::parse(
        &parser,
        fsl_foundation::SourceIdentity::new("test", "origin-stored-session"),
        "origin-stored-session.native",
        text.as_bytes(),
        fsl_cst::SyntaxLimits::default(),
    )
    .expect("origin session protocol parses");
    assert!(parsed.is_admissible(), "{:?}", parsed.diagnostics());
    let unit = fsl_forms::build_unit(&parsed).expect("origin session forms");
    let selected = fsl_semantics::model::intake::admit_unit(
        &unit.selections().models,
        &models,
        ModelNormalizationLimits::default(),
        setup_ctx.bounds(),
        setup_ctx.builder(),
    )
    .expect("reference-bearing model admission");
    let source = fsl_package::CheckedPackage::link(
        PackageDeclarations::assemble(
            parsed.source().reference().clone(),
            "origin-stored-session".to_owned(),
            unit,
            selected,
            Vec::new(),
            setup_ctx.bounds(),
            setup_ctx.builder(),
        )
        .expect("origin session declarations")
        .check(
            CheckMode::Linked,
            CheckingLimits::default(),
            &fsl_eval::value::S6aRewardEvaluator,
        )
        .expect("origin session model checks"),
    );
    let initial = DocumentRef {
        authority: "test".to_owned(),
        identity: "origin-stored-session-state".to_owned(),
    };
    let snapshot = serde_json::to_vec(&serde_json::json!({
        "format": "filament.state.snapshot/v1",
        "identity": {"authority": "test", "identity": "origin-stored-session-state"},
        "observation": "current", "model": {"identity": "example/config-version"},
        "anchor": {"kind": "initialization", "name": "start"},
        "populations": [{"population": "ix://example/config-version/config_history",
            "complete": true, "objects": [{"key": "c1", "type": "ix://example/config-version/ConfigVersion",
                "fields": {"versionNumber": {"integer": "1"}, "parent": {"present": {"reference": {"population": "ix://example/config-version/config_history", "key": "c2"}}}}},
                {"key": "c2", "type": "ix://example/config-version/ConfigVersion", "fields": {"versionNumber": {"integer": "2"}, "parent": {"absent": {}}}}]}]
    }))
    .expect("origin session snapshot serializes");
    let snapshots = BTreeMap::from([(initial.clone(), snapshot)]);
    let population = filament_checked::key::DeclarationKey {
        package: "example/config-version".to_owned(),
        node: "ix://example/config-version/config_history".to_owned(),
    };
    let request = ModelSimulationRequest {
        input: ModelCheckInput::source(&source)
            .with_native_kernel_compiler(std::sync::Arc::new(fsl_jit::NativeModelCompiler)),
        packages: &models,
        snapshots: &snapshots,
        initial: vec![initial],
        universes: vec![PopulationUniverse {
            population,
            keys: vec!["c1".to_owned(), "c2".to_owned()],
        }],
        limits: SubjectRunLimits {
            normalization: ModelNormalizationLimits::default(),
            observation: ObservationLimits::default(),
            expansion: ExpansionLimits {
                max_candidates: 100,
            },
            emit: fsl_package::EmitLimits::fixture(),
        },
    };
    let system = ModelSystem::new(request, &mut setup_ctx).expect("origin model system");
    assert!(system
        .prepare_native_successors(&setup_ctx, &mut PreparationMeter)
        .expect("reference-bearing native provider prepares"));
    let initial_ctx = root.exec();
    let state = system
        .generated_initial()
        .pull(&initial_ctx)
        .expect("generated reference state")
        .expect("the fixture generates an initial state");

    let packed = system
        .pack_state(&state, &initial_ctx)
        .expect("reference state packs")
        .expect("the finite reference state is admitted");
    let logical_len = system
        .packed_layout(&initial_ctx)
        .expect("reference packed layout")
        .expect("the finite reference state has a packed layout")
        .logical_byte_len();
    let mut expected_ctx = root.exec();
    let expected_writes = packed
        .with_row_bytes(|bytes| {
            let mut writes = Vec::new();
            system
                .native_expand_live(
                    fsl_eval::simulation::NativeExpansionParent::Packed(
                        bytes
                            .get(..logical_len)
                            .expect("packed logical state bytes"),
                    ),
                    &mut expected_ctx,
                    &mut |candidate, _| {
                        writes.push(candidate.writes.clone());
                        Ok::<(), fsl_eval::simulation::ExpansionFailure>(())
                    },
                )
                .expect("prepared provider supports exact expansion")
                .expect("reference parent expansion completes");
            writes
        })
        .expect("packed state row remains live");
    let mut ordinary_ctx = root.exec();
    let ordinary = system
        .successors(&state, &mut ordinary_ctx)
        .expect("the exact evaluator produces the reference successors");
    let expected_count = ordinary.successors.len();
    let mut expected_successors = BTreeMap::<_, Vec<_>>::new();
    for (transition, successor) in ordinary.successors {
        let label = system.shared_transition_key(&transition).unwrap();
        let concrete = system
            .state_key_bytes_with_budget(&successor, system.identity_limits(), &ordinary_ctx)
            .unwrap();
        expected_successors
            .entry((label, concrete))
            .or_default()
            .push(successor);
    }
    let (base_indices, _) = state.product_test_origin_custody().unwrap();
    let population = &system.populations()[0].key;
    let holder = base_indices
        .population_node_with_work(population, &mut |_| Ok::<_, std::convert::Infallible>(()))
        .unwrap()
        .unwrap();
    let owner = &state.state().populations[population]["c1"].type_identity;
    let fields = system
        .reference_model()
        .fields_shared(owner, initial_ctx.bounds(), initial_ctx.builder())
        .unwrap()
        .unwrap();
    let parent_identity = system
        .reference_model()
        .field_identity(fields.iter().find(|field| field.name == "parent").unwrap())
        .unwrap();
    let has_origin =
        |indices: &fsl_semantics::model::object_environment::ReferenceOriginIndices| {
            indices
                .field_reference_origins(holder, "c1", &parent_identity)
                .is_some_and(|origins| {
                    origins
                        .population_at_path(&[
                            filament_semantic_value::admission::PathStep::OptionValue,
                        ])
                        .is_some()
                })
        };
    assert!(
        has_origin(base_indices),
        "source fixture must carry the explicit population"
    );
    let mut arena =
        fsl_eval::simulation::ModelRowArena::try_new().expect("origin parent arena allocates");
    let parent = fsl_eval::simulation::NativeStoredParentRow::from_model_state(
        NativeParentOrdinal(91),
        &mut arena,
        &system,
        &state,
        &initial_ctx,
        &mut || Ok::<(), std::convert::Infallible>(()),
    )
    .expect("row and exact origin sidecar pair together");
    let next_row = parent.row().clone();
    let rows = [
        parent,
        fsl_eval::simulation::NativeStoredParentRow::product_test_raw(
            &system,
            NativeParentOrdinal(92),
            &next_row,
        ),
    ];
    let mut range = fsl_eval::simulation::NativeStoredParentRange::new(
        &system,
        &arena,
        &rows,
        &initial_ctx,
        &mut || Ok::<(), std::convert::Infallible>(()),
        NativeRowOrdinal(0),
    )
    .expect("one owner-validated parent");
    let mut run_ctx = root.exec();
    let mut session = match range.start_next_parent(&mut run_ctx, u64::MAX, u64::MAX) {
        Ok(fsl_eval::simulation::NativeStoredParentSessionStart::Ready(session)) => session,
        Ok(fsl_eval::simulation::NativeStoredParentSessionStart::Complete) => {
            panic!("the reference-bearing parent range is nonempty")
        }
        Ok(fsl_eval::simulation::NativeStoredParentSessionStart::Paused { .. }) => {
            panic!("unbounded origin parent preflight does not pause")
        }
        Err(error) => panic!("origin parent session starts: {error:?}"),
    };

    let mut sidecar_identity = None;
    let mut page_writes = Vec::new();
    let mut successors_checked = 0;
    let mut discovered = ExactStateStore::<Vec<u8>>::new(expected_count);
    let mut child = None;
    let mut inherited = None;
    let mut pages = Vec::new();
    loop {
        let page = session.next_page(1, u64::MAX, u64::MAX);
        let complete = matches!(
            page.state,
            fsl_eval::simulation::NativeExpansionPageState::Complete
        );
        assert!(
            complete
                || matches!(
                    page.state,
                    fsl_eval::simulation::NativeExpansionPageState::More
                ),
            "unexpected page state {:?}",
            page.state
        );
        pages.push(page);
        if complete {
            break;
        }
    }
    let repeated_terminal = session.next_page(1, u64::MAX, u64::MAX);
    drop(session);
    for page in pages {
        let sidecar = page
            .origin_custody()
            .expect("every page retains its exact reference-origin sidecar");
        assert_eq!(sidecar.parent(), NativeParentOrdinal(91));
        match (
            sidecar.writes(),
            state
                .product_test_origin_custody()
                .and_then(|(_, writes)| writes),
        ) {
            (Some(actual), Some(expected)) => {
                assert!(std::sync::Arc::ptr_eq(actual, expected));
            }
            (None, None) => {}
            _ => panic!("stored parent preserves the exact optional write-mask root"),
        }
        let identity = std::ptr::from_ref(sidecar);
        assert!(sidecar_identity.is_none_or(|first| first == identity));
        sidecar_identity = Some(identity);
        let delta_ctx = root.exec();
        let origin_page = page
            .candidate_origin_deltas(&system, &delta_ctx, &mut || {
                Ok::<(), std::convert::Infallible>(())
            })
            .expect("bounded candidate page exports origin deltas")
            .expect("reference-bearing parent exports its write origins");
        assert_eq!(origin_page.parent(), NativeParentOrdinal(91));
        for event in &page.events {
            let NativeExpansionPageEvent::Candidate(row) = event else {
                continue;
            };
            if row.disposition
                != fsl_eval::simulation::NativeExpansionCandidateDisposition::Successor
            {
                continue;
            }
            let outcome = page
                .post_key(&system, row, &delta_ctx)
                .expect("bound candidate projects");
            use fsl_eval::simulation::model::NativePostKeyOutcome;
            let key = match outcome {
                NativePostKeyOutcome::Encoded(key) | NativePostKeyOutcome::Projected(key) => key,
                failure => panic!("post key failed: {failure:?}"),
            };
            let label = system
                .native_transition_key_for_candidate(row, &delta_ctx)
                .unwrap();
            let expected = expected_successors
                .get_mut(&(label, key.bytes().collect::<Vec<_>>()))
                .and_then(Vec::pop)
                .expect("the provider's transition and post key match an exact successor");
            successors_checked += 1;
            let (concrete, _) = system
                .state_key(&expected, system.identity_limits(), &delta_ctx)
                .unwrap();
            let existing = discovered.lookup_projection(concrete.as_slice()).unwrap();
            let id = match (
                discovered
                    .discover_root_bytes(&key, || Ok(concrete))
                    .unwrap(),
                existing,
            ) {
                (Insertion::New(id), None) => id,
                (Insertion::Existing(id), Some(expected)) if id == expected => id,
                other => panic!("projection and canonical bytes chose different states: {other:?}"),
            };
            assert_eq!(discovered.lookup_projection(&key).unwrap(), Some(id));
            if row.writes.is_empty() {
                assert!(origin_page.deltas().is_empty());
                let adopted = page
                    .adopt_successor(
                        row,
                        &key,
                        Some(&origin_page),
                        NativeParentOrdinal(102),
                        &mut arena,
                    )
                    .unwrap();
                assert_eq!(adopted.row(), rows[0].row());
                inherited = Some(adopted);
                assert!(expected
                    .product_test_origin_custody()
                    .unwrap()
                    .0
                    .shares_storage_with(base_indices));
                continue;
            }
            let [delta] = origin_page.deltas() else {
                panic!("single-event page must have a single delta")
            };
            assert_eq!(delta.ordinal(), row.ordinal);
            if child.is_none() {
                use fsl_eval::simulation::model::NativeAdoptionError;
                let candidate = row;
                let next = NativeParentOrdinal(101);
                let adopt = |row, arena: &mut fsl_eval::simulation::ModelRowArena| {
                    page.adopt_successor(row, &key, Some(&origin_page), next, arena)
                };
                let foreign = candidate.clone();
                assert!(matches!(
                    adopt(&foreign, &mut arena),
                    Err(NativeAdoptionError::Binding)
                ));
                assert!(matches!(
                    page.adopt_successor(candidate, &key, None, next, &mut arena),
                    Err(NativeAdoptionError::Binding)
                ));
                let adopted = adopt(candidate, &mut arena).expect("adopt checked successor");
                arena
                    .with_row(adopted.row(), |row| {
                        assert_eq!(
                            &row[..logical_len],
                            candidate.post_state.as_deref().unwrap()
                        );
                        assert!(row[logical_len..].iter().all(|&byte| byte == 0));
                    })
                    .unwrap();
                child = Some(adopted);
            }
            assert_eq!(delta.parent(), NativeParentOrdinal(91));
            assert_eq!(delta.global_ordinal().0, delta.ordinal().0);
            assert_eq!(delta.writes().len(), 2);
            assert!(delta.writes().iter().all(|write| write
                .holder()
                .population
                .node
                .ends_with("/config_history")));
            assert_eq!(delta.writes()[0].holder().key, b"c1");
            assert_eq!(delta.writes()[1].holder().key, b"c2");
            assert!(delta
                .writes()
                .iter()
                .all(|write| write.field().node.ends_with("/parent")));
            assert!(
                !has_origin(delta.indices()),
                "even an equal write shadows the initial reference"
            );
        }
        for event in &page.events {
            if let fsl_eval::simulation::NativeExpansionPageEvent::Candidate(candidate) = event {
                page_writes.push(candidate.writes.clone());
            }
        }
        if matches!(
            &page.state,
            fsl_eval::simulation::NativeExpansionPageState::Complete
        ) {
            break;
        }
        assert!(matches!(
            &page.state,
            fsl_eval::simulation::NativeExpansionPageState::More
        ));
    }
    assert_eq!(page_writes, expected_writes);
    assert!(page_writes.iter().any(|writes| !writes.is_empty()));
    let children = [
        child.expect("a successor was adopted"),
        inherited.expect("a no-write successor was adopted"),
    ];
    let mut children_range = fsl_eval::simulation::NativeStoredParentRange::new(
        &system,
        &arena,
        &children,
        &initial_ctx,
        &mut || Ok::<(), std::convert::Infallible>(()),
        NativeRowOrdinal(1000),
    )
    .expect("adopted parent binds");
    let mut child_ctx = root.exec();
    let Ok(fsl_eval::simulation::NativeStoredParentSessionStart::Ready(mut second)) =
        children_range.start_next_parent(&mut child_ctx, u64::MAX, u64::MAX)
    else {
        panic!("adopted parent starts without materialization")
    };
    let next_page = second.next_page(1, u64::MAX, u64::MAX);
    assert_eq!(
        next_page.origin_custody().unwrap().parent(),
        NativeParentOrdinal(101)
    );
    while matches!(
        second.next_page(32, u64::MAX, u64::MAX).state,
        fsl_eval::simulation::NativeExpansionPageState::More
    ) {}
    drop(second);
    let Ok(fsl_eval::simulation::NativeStoredParentSessionStart::Ready(mut idle_session)) =
        children_range.start_next_parent(&mut child_ctx, u64::MAX, u64::MAX)
    else {
        panic!("no-write child starts")
    };
    let idle_page = idle_session.next_page(1, u64::MAX, u64::MAX);
    let idle_custody = idle_page
        .origin_custody()
        .expect("a no-write step retains custody");
    assert_eq!(idle_custody.parent(), NativeParentOrdinal(102));
    assert_eq!(
        idle_custody.writes().map(std::sync::Arc::as_ptr),
        state
            .product_test_origin_custody()
            .and_then(|(_, writes)| writes)
            .map(std::sync::Arc::as_ptr)
    );
    assert!(idle_custody.indices().shares_storage_with(base_indices));
    assert!(has_origin(idle_custody.indices()));
    assert!(!has_origin(next_page.origin_custody().unwrap().indices()));
    assert_eq!(successors_checked, expected_count);
    assert_eq!(repeated_terminal.parent, NativeParentOrdinal(91));
    assert!(matches!(
        &repeated_terminal.state,
        fsl_eval::simulation::NativeExpansionPageState::Complete
    ));
    let repeated_sidecar = repeated_terminal
        .origin_custody()
        .expect("repeated terminal page retains the completed parent's custody");
    assert_eq!(
        std::ptr::from_ref(repeated_sidecar),
        sidecar_identity.expect("the first page captured the sidecar identity")
    );

    let plain_model = Model {
        package: "test/native-stored-no-origin-sidecar",
        alias: "M",
        object: "Cell",
        population: "Cells",
        symmetric: false,
        fields: vec![Field {
            name: "f0",
            range: Some((0, 1)),
        }],
        operations: vec![Operation {
            name: "step",
            modifies: &["f0"],
        }],
    };
    let plain_cells: [Object<'_>; 1] = [("x", &[("f0", 0)])];
    let plain_world = World::new(plain_model, "", &[&plain_cells]);
    let mut plain_subject = plain_world.subject(&["x"]);
    plain_subject.simulation.input = plain_subject
        .simulation
        .input
        .clone()
        .with_native_kernel_compiler(std::sync::Arc::new(fsl_jit::NativeModelCompiler));
    let mut plain_setup = root.exec();
    let plain_system = ModelSystem::new(plain_subject.simulation, &mut plain_setup)
        .expect("reference-free finite model admits");
    assert!(plain_system
        .prepare_native_successors(&plain_setup, &mut PreparationMeter)
        .expect("reference-free provider prepares"));
    let plain_state = plain_system
        .generated_initial()
        .pull(&plain_setup)
        .expect("reference-free initial generator")
        .expect("reference-free state exists");
    let mut plain_arena = fsl_eval::simulation::ModelRowArena::try_new()
        .expect("reference-free parent arena allocates");
    let plain_parent = fsl_eval::simulation::NativeStoredParentRow::from_model_state(
        NativeParentOrdinal(92),
        &mut plain_arena,
        &plain_system,
        &plain_state,
        &plain_setup,
        &mut || Ok::<(), std::convert::Infallible>(()),
    )
    .expect("reference-free row packs without origin storage");
    let plain_rows = [plain_parent];
    let mut plain_range = fsl_eval::simulation::NativeStoredParentRange::new(
        &plain_system,
        &plain_arena,
        &plain_rows,
        &plain_setup,
        &mut || Ok::<(), std::convert::Infallible>(()),
        NativeRowOrdinal(0),
    )
    .expect("reference-free parent order is valid");
    let mut plain_run = root.exec();
    let mut plain_session = match plain_range.start_next_parent(&mut plain_run, u64::MAX, u64::MAX)
    {
        Ok(fsl_eval::simulation::NativeStoredParentSessionStart::Ready(session)) => session,
        Ok(fsl_eval::simulation::NativeStoredParentSessionStart::Complete) => {
            panic!("reference-free parent range is nonempty")
        }
        Ok(fsl_eval::simulation::NativeStoredParentSessionStart::Paused { .. }) => {
            panic!("unbounded reference-free parent does not pause")
        }
        Err(error) => panic!("reference-free parent session starts: {error:?}"),
    };
    let plain_page = plain_session.next_page(1, u64::MAX, u64::MAX);
    assert!(plain_page.origin_custody().is_none());
    let plain_delta_ctx = root.exec();
    assert!(plain_page
        .candidate_origin_deltas(&plain_system, &plain_delta_ctx, &mut || Ok::<
            (),
            std::convert::Infallible,
        >(()),)
        .expect("reference-free pages need no origin work")
        .is_none());
}

#[trace("FR-1070-AC-4")]
#[test]
fn liveness_request_outside_native_capability_routes_to_the_reference_explorer() {
    let model = Model {
        package: "test/native-liveness-fallback",
        alias: "M",
        object: "Cell",
        population: "Cells",
        symmetric: false,
        fields: vec![Field {
            name: "f0",
            range: Some((0, 1)),
        }],
        operations: vec![Operation {
            name: "step",
            modifies: &["f0"],
        }],
    };
    let body = concat!(
        "pre CanStep using v on M::Cell::step { true }\n",
        "post Step using v on M::Cell::step { pre(self.f0) = 0 and self.f0 = 1 }\n",
        "temporal NativeOracle using t over (c: M::Cell) on origin { eventually holds(c.f0 = 1) }\n",
    );
    let profile = "profile t = \"filament.temporal.infinite-trace/v1\";\n";
    let cell: [Object<'_>; 1] = [("x", &[("f0", 0)])];
    let world = World::with_profiles(model, profile, body, &[&cell]);
    let reference = outcome(&world, false, 1, ModelCheckLimits::default());
    let compiled = outcome(&world, true, 1, ModelCheckLimits::default());
    assert_eq!(
        format!("{compiled:?}"),
        format!("{reference:?}"),
        "a liveness request outside the native capability uses exact EN-1 reference behavior"
    );
}

#[trace("FR-1070-AC-1")]
#[test]
fn observed_phase_session_checks_selected_clauses_before_cpu_evaluation() {
    let model = Model {
        package: "test/native-phase-session",
        alias: "M",
        object: "Cell",
        population: "Cells",
        symmetric: false,
        fields: vec![Field {
            name: "f0",
            range: Some((0, 1)),
        }],
        operations: vec![Operation {
            name: "step",
            modifies: &["f0"],
        }],
    };
    let body = concat!(
        "pre Bounds using v on M::Cell::step { self.f0 = 0 or self.f0 = 1 }\n",
        "pre Enabled using v on M::Cell::step { self.f0 = 0 }\n",
        "post Step using v on M::Cell::step { pre(self.f0) = 0 and self.f0 = 1 }\n",
    );
    let cells: [Object<'_>; 2] = [("x", &[("f0", 0)]), ("y", &[("f0", 1)])];
    let world = World::new(model, body, &[&cells]);
    let mut subject = world.subject(&["x", "y"]);
    subject.simulation.input = subject
        .simulation
        .input
        .clone()
        .with_native_kernel_compiler(std::sync::Arc::new(fsl_jit::NativeModelCompiler));
    let root = TestRoot::new();
    let mut setup_ctx = root.exec();
    let system = fsl_eval::simulation::model::ModelSystem::new(subject.simulation, &mut setup_ctx)
        .expect("the checked finite model admits");
    assert!(system
        .prepare_native_successors(&setup_ctx, &mut PreparationMeter)
        .expect("the compiled provider prepares"));

    let ir = system
        .native_model_ir(&setup_ctx, &mut || Ok::<(), std::convert::Infallible>(()))
        .expect("the same admitted model exports")
        .expect("the model has a finite native layout");
    let mut measured_compiler_budget = RecordingPreparationMeter::default();
    fsl_jit::NativeModelCompiler
        .prepare(ir.clone(), &mut measured_compiler_budget)
        .expect("the baseline compiler preparation succeeds");
    let mut exact_cpu_budget = BudgetPreparationMeter::new(
        measured_compiler_budget.visits,
        measured_compiler_budget.retained_bytes,
    );
    let mut verifier_meter = RecordingPreparationMeter {
        reuse_capability: Some(NativeKernelPreparationCapability::new()),
        ..RecordingPreparationMeter::default()
    };
    let prepared_verifier = fsl_jit::NativeModelCompiler
        .prepare(ir, &mut exact_cpu_budget)
        .expect("CPU-only preparation succeeds at exactly its measured work/code budget");
    assert_eq!(exact_cpu_budget.visits, measured_compiler_budget.visits);
    assert_eq!(
        exact_cpu_budget.retained_bytes,
        measured_compiler_budget.retained_bytes
    );
    let verifier = prepared_verifier
        .candidate_phase_verifier(0, &mut verifier_meter)
        .expect("the operation phase verifier binds");
    assert!(verifier_meter.visits > 0);
    assert!(verifier_meter.retained_bytes > 0);
    let requested_work = verifier_meter.visits;
    let requested_bytes = verifier_meter.retained_bytes;
    let verifier_again = prepared_verifier
        .candidate_phase_verifier(0, &mut verifier_meter)
        .expect("the cached operation verifier reuses the admitted binding");
    assert_eq!(verifier_meter.visits, requested_work);
    assert_eq!(verifier_meter.retained_bytes, requested_bytes);
    drop(verifier_again);
    let mut observer = RecordingPhaseObserver {
        verifier,
        seen: Vec::new(),
    };

    let layout = system
        .native_state_layout(&setup_ctx, &mut || Ok::<(), std::convert::Infallible>(()))
        .expect("the packed layout exports");
    let mut predecessor = vec![0; layout.bit_len.div_ceil(8)];
    for (key, value) in [(b"x".as_slice(), 0), (b"y".as_slice(), 1)] {
        let object = layout
            .objects
            .iter()
            .find(|object| object.identity.key == key)
            .expect("each parent object is in the packed layout");
        predecessor[object.presence_bit / 8] |= 1 << (object.presence_bit % 8);
        let field = &object.variants[0].fields[0];
        if value != 0 {
            predecessor[field.bit_offset / 8] |= 1 << (field.bit_offset % 8);
        }
    }
    let mut cursor_ctx = root.exec();
    let observed_preflight = preflight_cursor(
        &system,
        NativeParentOrdinal(41),
        NativeRowOrdinal(100),
        &predecessor,
        &mut cursor_ctx,
    );
    let mut cursor = system
        .native_expansion_cursor_with_observer(
            NativeParentOrdinal(41),
            NativeRowOrdinal(100),
            &observed_preflight,
            &mut cursor_ctx,
            &mut observer,
        )
        .expect("the compiled provider has an observed session")
        .expect("the observed session starts");
    let mut dispositions = Vec::new();
    while let Some(candidate) = cursor
        .next_candidate()
        .expect("the same-input verifier agrees with CPU evaluation")
    {
        dispositions.push(candidate.disposition);
    }
    drop(cursor);
    assert_eq!(
        dispositions,
        vec![
            fsl_eval::simulation::NativeExpansionCandidateDisposition::PreconditionAccepted,
            fsl_eval::simulation::NativeExpansionCandidateDisposition::PostconditionRejected,
            fsl_eval::simulation::NativeExpansionCandidateDisposition::Successor,
            fsl_eval::simulation::NativeExpansionCandidateDisposition::PreconditionRejected,
        ]
    );
    assert_eq!(
        observer.seen,
        vec![
            (
                NativeCandidatePhase::Precondition,
                NativeParentOrdinal(41),
                NativeRowOrdinal(100),
                Some(0),
                None
            ),
            (
                NativeCandidatePhase::Precondition,
                NativeParentOrdinal(41),
                NativeRowOrdinal(100),
                Some(1),
                None
            ),
            (
                NativeCandidatePhase::Postcondition,
                NativeParentOrdinal(41),
                NativeRowOrdinal(101),
                None,
                Some(0)
            ),
            (
                NativeCandidatePhase::Postcondition,
                NativeParentOrdinal(41),
                NativeRowOrdinal(102),
                None,
                Some(0)
            ),
            (
                NativeCandidatePhase::Precondition,
                NativeParentOrdinal(41),
                NativeRowOrdinal(103),
                Some(0),
                None
            ),
            (
                NativeCandidatePhase::Precondition,
                NativeParentOrdinal(41),
                NativeRowOrdinal(103),
                Some(1),
                None
            ),
        ],
        "each bounded one-row hook follows canonical candidate and clause order"
    );

    let binding = NativeCandidatePhaseObserver::binding(&observer, 0)
        .expect("operation binding remains available")
        .clone();
    let mut failing_observer = FailingPhaseObserver { binding };
    let mut failure_ctx = root.exec();
    let failure_preflight = preflight_cursor(
        &system,
        NativeParentOrdinal(41),
        NativeRowOrdinal(100),
        &predecessor,
        &mut failure_ctx,
    );
    let mut failing_cursor = system
        .native_expansion_cursor_with_observer(
            NativeParentOrdinal(41),
            NativeRowOrdinal(100),
            &failure_preflight,
            &mut failure_ctx,
            &mut failing_observer,
        )
        .expect("the compiled provider has an observed session")
        .expect("the failing observer binds");
    assert!(matches!(
        failing_cursor.next_candidate(),
        Err(stop)
            if stop.parent == NativeParentOrdinal(41)
                && stop.ordinal == fsl_eval::simulation::NativeExpansionOrdinal(0)
                && stop.global_ordinal == Some(NativeRowOrdinal(100))
                && matches!(
                    stop.error,
                    fsl_eval::simulation::NativeExpansionError::Provider(provider_stop)
                        if provider_stop.failure == NativeKernelProviderFailure::Backend
                )
    ));
}

#[test]
#[ignore = "requires a qualified CUDA device"]
#[trace("FR-1070-AC-16")]
fn gpu_observer_uses_bounded_range_and_provider_failure_cannot_commit_parent() {
    let mut source = fsl_bench::mc::ring(1, 1, false, "");
    source
        .profiles
        .push_str("profile val = \"filament.value.complete/v1\";\n");
    source.integers[0] = ("Level".to_owned(), 0, 1);
    source.objects[0].1[0].1 = 0;
    source.operations[0]
        .parameters
        .push(("amount".to_owned(), "ix://bench/ring/Level".to_owned()));
    source.operations[0].modifies.clear();
    source.body = concat!(
        "pre Enabled using v on M::Cell::step { true }\n",
        "post Step using v on M::Cell::step { amount < 1 }\n",
    )
    .to_owned();
    let world =
        fsl_bench::world::World::build_with_context(&source, &fsl_cst::ParserContext::new())
            .expect("the bounded model and clauses check");
    let root = TestRoot::new();
    let mut setup_ctx = root.exec();
    let mut simulation = world.simulation();
    simulation.input = simulation
        .input
        .clone()
        .with_native_kernel_compiler(std::sync::Arc::new(fsl_jit::NativeModelCompiler));
    let system = fsl_eval::simulation::model::ModelSystem::new(simulation, &mut setup_ctx)
        .expect("the checked model admits");
    assert!(system
        .prepare_native_successors(&setup_ctx, &mut PreparationMeter)
        .expect("the native provider prepares"));
    let ir = system
        .native_model_ir(&setup_ctx, &mut || Ok::<(), std::convert::Infallible>(()))
        .expect("the admitted model exports")
        .expect("the model has a finite native layout");
    let binding = NativeCandidateVerifierBinding::from_model_layout_metered(
        std::sync::Arc::new(ir),
        0,
        &mut || PreparationMeter.visit(),
        &mut |bytes| PreparationMeter.retain_code(bytes),
    )
    .expect("the GPU observer binds the exact operation and layout");
    let initial = system
        .initial_states(&setup_ctx)
        .expect("the model has an admitted root")
        .into_iter()
        .next()
        .expect("the initial root exists");
    let packed = system
        .pack_state(&initial, &setup_ctx)
        .expect("the root packs")
        .expect("the model has a packed state");
    let padded = packed
        .with_row_bytes(<[u8]>::to_vec)
        .expect("packed state bytes are available");
    let parent_bytes = padded[..binding.layout().logical_byte_len].to_vec();
    let mut arena = fsl_eval::simulation::ModelRowArena::try_new()
        .expect("the stored GPU parent arena allocates");
    let padded_parent = binding
        .layout()
        .pad_logical_row(&parent_bytes)
        .expect("the CPU-owned packed row pads to the shared stride");
    let row = arena
        .intern(
            fsl_eval::simulation::runtime_contract::RowLayout::validate(
                &*system.packed_layout(&setup_ctx).unwrap().unwrap(),
                &padded_parent,
            )
            .unwrap(),
        )
        .expect("the CPU-owned packed row is retained once");
    let stored_rows = [NativeStoredParentRow::product_test_raw(
        &system,
        NativeParentOrdinal(41),
        &row,
    )];

    let mut gpu = fsl_gpu_plan::NativeCandidateGpuVerifier::new(
        binding.clone(),
        std::num::NonZeroUsize::new(8).expect("nonzero row limit"),
        usize::MAX,
        Cancel::new(),
    );
    let mut range = new_stored_parent_range(
        &system,
        &arena,
        &stored_rows,
        &setup_ctx,
        NativeRowOrdinal(100),
    );
    let mut observed_ctx = root.exec();
    let page = {
        let start = range
            .start_next_parent_with_observer(&mut observed_ctx, &mut gpu, u64::MAX, u64::MAX)
            .expect("the parent preflight succeeds");
        let fsl_eval::simulation::NativeStoredParentSessionStart::Ready(mut session) = start else {
            panic!("the parent starts without a resource pause");
        };
        let page = session.next_page(8, u64::MAX, u64::MAX);
        drop(session);
        page
    };
    assert!(matches!(
        page.state,
        fsl_eval::simulation::NativeExpansionPageState::Complete
    ));
    let dispositions = page
        .events
        .iter()
        .filter_map(|event| match event {
            NativeExpansionPageEvent::Candidate(candidate) => Some(candidate.disposition),
            NativeExpansionPageEvent::Invariant(_) => None,
        })
        .collect::<Vec<_>>();
    assert_eq!(
        dispositions,
        vec![
            fsl_eval::simulation::NativeExpansionCandidateDisposition::PreconditionAccepted,
            fsl_eval::simulation::NativeExpansionCandidateDisposition::Successor,
            fsl_eval::simulation::NativeExpansionCandidateDisposition::PreconditionAccepted,
            fsl_eval::simulation::NativeExpansionCandidateDisposition::PostconditionRejected,
        ],
        "GPU postcondition outcomes match the CPU cursor's same-input checks"
    );
    assert!(range.is_complete());

    let mut failing_gpu = fsl_gpu_plan::NativeCandidateGpuVerifier::new(
        binding,
        std::num::NonZeroUsize::new(8).expect("nonzero row limit"),
        0,
        Cancel::new(),
    );
    let mut failing_range = new_stored_parent_range(
        &system,
        &arena,
        &stored_rows,
        &setup_ctx,
        NativeRowOrdinal(100),
    );
    let mut failing_ctx = root.exec();
    let stopped = {
        let start = failing_range
            .start_next_parent_with_observer(&mut failing_ctx, &mut failing_gpu, u64::MAX, u64::MAX)
            .expect("the failure case preflight succeeds");
        let fsl_eval::simulation::NativeStoredParentSessionStart::Ready(mut session) = start else {
            panic!("the parent starts before the device byte cap is applied");
        };
        let stopped = session.next_page(8, u64::MAX, u64::MAX);
        drop(session);
        stopped
    };
    assert_eq!(stopped.events.len(), 1);
    assert!(
        matches!(
            stopped.events.first(),
            Some(NativeExpansionPageEvent::Candidate(candidate))
                if candidate.global_ordinal == NativeRowOrdinal(100)
                    && candidate.disposition
                        == fsl_eval::simulation::NativeExpansionCandidateDisposition::PreconditionAccepted
        ),
        "the committed prefix keeps rank zero's precondition acceptance"
    );
    assert!(matches!(
        stopped.state,
        fsl_eval::simulation::NativeExpansionPageState::Stopped(ref stop)
            if matches!(
                stop.error,
                fsl_eval::simulation::NativeExpansionError::Provider(provider)
                    if provider.failure == NativeKernelProviderFailure::Backend
                        && stop.global_ordinal == Some(NativeRowOrdinal(101))
            )
    ));
    assert!(!failing_range.is_complete());
    assert_eq!(failing_range.next_global_ordinal(), NativeRowOrdinal(100));
}

struct FailAfterGpuAtOrdinal {
    verifier: fsl_gpu_plan::NativeCandidateGpuVerifier,
    fail_at: NativeRowOrdinal,
    verified_sentinel: bool,
}

struct ForeignBindingObserver {
    binding: NativeCandidateVerifierBinding,
    verify_called: bool,
}

struct SwappingBindingObserver {
    binding: NativeCandidateVerifierBinding,
    replacement: NativeCandidateVerifierBinding,
    swapped: bool,
}

impl NativeCandidatePhaseObserver for SwappingBindingObserver {
    fn binding(&self, operation: u32) -> Option<&NativeCandidateVerifierBinding> {
        (operation == self.binding.operation_index()).then_some(&self.binding)
    }

    fn observes(&self, operation: u32, phase: NativeCandidatePhase) -> bool {
        operation == self.binding.operation_index() && phase == NativeCandidatePhase::Postcondition
    }

    fn verify(
        &mut self,
        batch: &fsl_eval::simulation::NativePreparedCandidateBatch,
    ) -> Result<NativeCandidatePhaseReply, NativeKernelProviderFailure> {
        self.binding = self.replacement.clone();
        self.swapped = true;
        Ok(NativeCandidatePhaseReply {
            phase: batch.phase(),
            outcomes: batch
                .rows()
                .iter()
                .map(|row| fsl_eval::simulation::NativeCandidatePhaseOutcome {
                    parent: row.parent,
                    ordinal: row.ordinal,
                    disposition: fsl_eval::simulation::NativeCandidatePhaseDisposition::Accepted,
                })
                .collect(),
        })
    }
}

impl NativeCandidatePhaseObserver for ForeignBindingObserver {
    fn binding(&self, operation: u32) -> Option<&NativeCandidateVerifierBinding> {
        (operation == self.binding.operation_index()).then_some(&self.binding)
    }

    fn observes(&self, operation: u32, phase: NativeCandidatePhase) -> bool {
        operation == self.binding.operation_index() && phase == NativeCandidatePhase::Postcondition
    }

    fn verify(
        &mut self,
        _batch: &fsl_eval::simulation::NativePreparedCandidateBatch,
    ) -> Result<NativeCandidatePhaseReply, NativeKernelProviderFailure> {
        self.verify_called = true;
        Err(NativeKernelProviderFailure::Backend)
    }
}

impl NativeCandidatePhaseObserver for FailAfterGpuAtOrdinal {
    fn begin_cursor(&mut self) {
        NativeCandidatePhaseObserver::begin_cursor(&mut self.verifier);
    }

    fn bind_model(
        &mut self,
        model: &fsl_eval::simulation::NativeModelIr,
    ) -> Result<(), NativeKernelProviderFailure> {
        NativeCandidatePhaseObserver::bind_model(&mut self.verifier, model)
    }

    fn binding(&self, operation: u32) -> Option<&NativeCandidateVerifierBinding> {
        NativeCandidatePhaseObserver::binding(&self.verifier, operation)
    }

    fn observes(&self, operation: u32, phase: NativeCandidatePhase) -> bool {
        NativeCandidatePhaseObserver::observes(&self.verifier, operation, phase)
    }

    fn verify(
        &mut self,
        batch: &fsl_eval::simulation::NativePreparedCandidateBatch,
    ) -> Result<NativeCandidatePhaseReply, NativeKernelProviderFailure> {
        let reply = NativeCandidatePhaseObserver::verify(&mut self.verifier, batch)?;
        if batch
            .rows()
            .first()
            .is_some_and(|row| row.ordinal == self.fail_at)
        {
            self.verified_sentinel = reply.outcomes.first().is_some_and(|outcome| {
                outcome.disposition
                    == fsl_eval::simulation::NativeCandidatePhaseDisposition::Accepted
            });
            Err(NativeKernelProviderFailure::Backend)
        } else {
            Ok(reply)
        }
    }
}

#[test]
#[ignore = "requires a qualified CUDA device"]
#[trace("FR-1070-AC-16")]
fn observed_range_second_page_sentinel_runs_provider_and_cannot_commit_on_stop() {
    let mut source = fsl_bench::mc::ring(1, 1, false, "");
    source
        .profiles
        .push_str("profile val = \"filament.value.complete/v1\";\n");
    source.integers[0] = ("Level".to_owned(), 0, 256);
    source.objects[0].1[0].1 = 0;
    source.operations[0]
        .parameters
        .push(("amount".to_owned(), "ix://bench/ring/Level".to_owned()));
    source.operations[0].modifies.clear();
    source.body = concat!(
        "pre Enabled using v on M::Cell::step { amount = 256 }\n",
        "post Step using v on M::Cell::step { amount >= 256 }\n",
    )
    .to_owned();
    let world =
        fsl_bench::world::World::build_with_context(&source, &fsl_cst::ParserContext::new())
            .expect("the bounded model and clauses check");
    let root = TestRoot::new();
    let mut setup_ctx = root.exec();
    let mut simulation = world.simulation();
    simulation.input = simulation
        .input
        .clone()
        .with_native_kernel_compiler(std::sync::Arc::new(fsl_jit::NativeModelCompiler));
    let system = fsl_eval::simulation::model::ModelSystem::new(simulation, &mut setup_ctx)
        .expect("the checked model admits");
    assert!(system
        .prepare_native_successors(&setup_ctx, &mut PreparationMeter)
        .expect("the native provider prepares"));
    let ir = system
        .native_model_ir(&setup_ctx, &mut || Ok::<(), std::convert::Infallible>(()))
        .expect("the admitted model exports")
        .expect("the model has a finite native layout");
    let mut foreign_ir = ir.clone();
    foreign_ir.operations[0].postconditions[0]
        .name
        .push_str("_foreign_binding_control");
    let foreign_binding = NativeCandidateVerifierBinding::from_model_layout_metered(
        std::sync::Arc::new(foreign_ir),
        0,
        &mut || Ok::<(), std::convert::Infallible>(()),
        &mut |_| Ok::<(), std::convert::Infallible>(()),
    )
    .expect("foreign binding retains the same packed layout shape");
    let binding = NativeCandidateVerifierBinding::from_model_layout_metered(
        std::sync::Arc::new(ir),
        0,
        &mut || PreparationMeter.visit(),
        &mut |bytes| PreparationMeter.retain_code(bytes),
    )
    .expect("the observer binds the checked operation and metered layout");
    let initial = system
        .initial_states(&setup_ctx)
        .expect("the model has an admitted root")
        .into_iter()
        .next()
        .expect("the initial root exists");
    let packed = system
        .pack_state(&initial, &setup_ctx)
        .expect("the root packs")
        .expect("the model has a packed state");
    let padded = packed
        .with_row_bytes(<[u8]>::to_vec)
        .expect("packed state bytes are available");
    let parent_bytes = padded[..binding.layout().logical_byte_len].to_vec();
    let mut arena = fsl_eval::simulation::ModelRowArena::try_new()
        .expect("the stored sentinel arena allocates");
    let padded_parent = binding
        .layout()
        .pad_logical_row(&parent_bytes)
        .expect("the parent is padded according to the binding layout");
    let row = arena
        .intern(
            fsl_eval::simulation::runtime_contract::RowLayout::validate(
                &*system.packed_layout(&setup_ctx).unwrap().unwrap(),
                &padded_parent,
            )
            .unwrap(),
        )
        .expect("the parent row is stored once");
    let stored_rows = [NativeStoredParentRow::product_test_raw(
        &system,
        NativeParentOrdinal(41),
        &row,
    )];

    let mut foreign_observer = ForeignBindingObserver {
        binding: foreign_binding,
        verify_called: false,
    };
    let mut foreign_range = new_stored_parent_range(
        &system,
        &arena,
        &stored_rows,
        &setup_ctx,
        NativeRowOrdinal(100),
    );
    let mut foreign_ctx = root.exec();
    {
        let start = foreign_range
            .start_next_parent_with_observer(
                &mut foreign_ctx,
                &mut foreign_observer,
                u64::MAX,
                u64::MAX,
            )
            .expect("foreign observer enters the same provider path");
        let fsl_eval::simulation::NativeStoredParentSessionStart::Ready(mut session) = start else {
            panic!("foreign-binding control starts without a resource pause");
        };
        let foreign_prefix = session.next_page(257, u64::MAX, u64::MAX);
        assert_eq!(foreign_prefix.events.len(), 257);
        assert!(matches!(
            foreign_prefix.events.first(),
            Some(NativeExpansionPageEvent::Candidate(candidate))
                if candidate.global_ordinal == NativeRowOrdinal(100)
                    && candidate.disposition
                        == fsl_eval::simulation::NativeExpansionCandidateDisposition::PreconditionRejected
        ));
        assert!(matches!(
            foreign_prefix.events.last(),
            Some(NativeExpansionPageEvent::Candidate(candidate))
                if candidate.global_ordinal == NativeRowOrdinal(356)
                    && candidate.disposition
                        == fsl_eval::simulation::NativeExpansionCandidateDisposition::PreconditionAccepted
        ));
        assert!(matches!(
            foreign_prefix.state,
            fsl_eval::simulation::NativeExpansionPageState::More
        ));
        let foreign_page = session.next_page(1, u64::MAX, u64::MAX);
        assert!(foreign_page.events.is_empty());
        assert!(matches!(
            foreign_page.state,
            fsl_eval::simulation::NativeExpansionPageState::Stopped(ref stop)
                if matches!(
                    stop.error,
                    fsl_eval::simulation::NativeExpansionError::Provider(provider)
                        if provider.failure == NativeKernelProviderFailure::MalformedOutput
                )
        ));
        assert_eq!(foreign_page.next_global_ordinal, NativeRowOrdinal(357));
        drop(session);
    }
    assert!(!foreign_observer.verify_called);
    assert!(!foreign_range.is_complete());

    let mut swapping_observer = SwappingBindingObserver {
        binding: binding.clone(),
        replacement: foreign_observer.binding.clone(),
        swapped: false,
    };
    let mut swapping_range = new_stored_parent_range(
        &system,
        &arena,
        &stored_rows,
        &setup_ctx,
        NativeRowOrdinal(100),
    );
    let mut swapping_ctx = root.exec();
    {
        let start = swapping_range
            .start_next_parent_with_observer(
                &mut swapping_ctx,
                &mut swapping_observer,
                u64::MAX,
                u64::MAX,
            )
            .expect("binding-swap control enters the same provider path");
        let fsl_eval::simulation::NativeStoredParentSessionStart::Ready(mut session) = start else {
            panic!("binding-swap control starts without a resource pause");
        };
        let swapped_prefix = session.next_page(257, u64::MAX, u64::MAX);
        assert_eq!(swapped_prefix.events.len(), 257);
        assert!(matches!(
            swapped_prefix.state,
            fsl_eval::simulation::NativeExpansionPageState::More
        ));
        let swapped_page = session.next_page(1, u64::MAX, u64::MAX);
        assert!(swapped_page.events.is_empty());
        assert!(matches!(
            swapped_page.state,
            fsl_eval::simulation::NativeExpansionPageState::Stopped(ref stop)
                if matches!(
                    stop.error,
                    fsl_eval::simulation::NativeExpansionError::Provider(provider)
                        if provider.failure == NativeKernelProviderFailure::MalformedOutput
                )
        ));
        assert_eq!(swapped_page.next_global_ordinal, NativeRowOrdinal(357));
        drop(session);
    }
    assert!(swapping_observer.swapped);
    assert!(!swapping_range.is_complete());

    let verifier = fsl_gpu_plan::NativeCandidateGpuVerifier::new(
        binding,
        std::num::NonZeroUsize::new(1).expect("nonzero row limit"),
        usize::MAX,
        Cancel::new(),
    );
    let mut observer = FailAfterGpuAtOrdinal {
        verifier,
        fail_at: NativeRowOrdinal(357),
        verified_sentinel: false,
    };
    let mut cpu_range = new_stored_parent_range(
        &system,
        &arena,
        &stored_rows,
        &setup_ctx,
        NativeRowOrdinal(100),
    );
    let mut cpu_ctx = root.exec();
    let cpu_prefix = {
        let cpu_start = cpu_range
            .start_next_parent(&mut cpu_ctx, u64::MAX, u64::MAX)
            .expect("the same stored parent opens on the CPU reference path");
        let fsl_eval::simulation::NativeStoredParentSessionStart::Ready(mut cpu_session) =
            cpu_start
        else {
            panic!("the CPU parent starts without a resource pause");
        };
        let cpu_prefix = cpu_session.next_page(257, u64::MAX, u64::MAX);
        drop(cpu_session);
        cpu_prefix
    };
    assert_eq!(cpu_prefix.events.len(), 257);
    assert!(matches!(
        cpu_prefix.state,
        fsl_eval::simulation::NativeExpansionPageState::More
    ));
    let cpu_baseline_scratch = cpu_prefix.scratch_bytes;
    let cpu_event_identity = cpu_prefix
        .events
        .iter()
        .map(|event| format!("{event:?}"))
        .collect::<Vec<_>>();
    assert!(!cpu_range.is_complete());

    let mut range = new_stored_parent_range(
        &system,
        &arena,
        &stored_rows,
        &setup_ctx,
        NativeRowOrdinal(100),
    );
    let mut range_ctx = root.exec();
    {
        let start = range
            .start_next_parent_with_observer(&mut range_ctx, &mut observer, u64::MAX, u64::MAX)
            .expect("the parent preflight succeeds");
        let fsl_eval::simulation::NativeStoredParentSessionStart::Ready(mut session) = start else {
            panic!("the parent starts without a resource pause");
        };
        let row_pause = session.next_page(257, u64::MAX, cpu_baseline_scratch);
        let fsl_eval::simulation::NativeExpansionPageState::Paused {
            required_scratch_bytes: observer_scratch,
            ..
        } = row_pause.state
        else {
            panic!("the CPU baseline scratch allowance pauses before the observer row");
        };
        assert!(
            observer_scratch > cpu_baseline_scratch,
            "the retained observer row requires scratch beyond the same-split CPU baseline"
        );
        let paused_row_count = row_pause.events.len();
        let resume_row_count = cpu_prefix
            .events
            .len()
            .checked_sub(paused_row_count)
            .expect("the observed prefix cannot exceed the CPU baseline page");
        assert!(resume_row_count > 0, "the observer row remains paused");
        let paused_event_identity = row_pause
            .events
            .iter()
            .map(|event| format!("{event:?}"))
            .collect::<Vec<_>>();
        let cpu_paused_identity = cpu_prefix.events[..row_pause.events.len()]
            .iter()
            .map(|event| format!("{event:?}"))
            .collect::<Vec<_>>();
        assert_eq!(paused_event_identity, cpu_paused_identity);
        let observer_prefix = session.next_page(resume_row_count, u64::MAX, observer_scratch);
        assert_eq!(observer_prefix.events.len(), resume_row_count);
        assert!(matches!(
            observer_prefix.events.last(),
            Some(NativeExpansionPageEvent::Candidate(candidate))
                if candidate.global_ordinal == NativeRowOrdinal(356)
                    && candidate.disposition
                        == fsl_eval::simulation::NativeExpansionCandidateDisposition::PreconditionAccepted
        ));
        let combined_events = row_pause
            .events
            .iter()
            .chain(&observer_prefix.events)
            .map(|event| format!("{event:?}"))
            .collect::<Vec<_>>();
        assert_eq!(combined_events, cpu_event_identity);
        assert_eq!(
            observer_prefix.next_local_ordinal,
            cpu_prefix.next_local_ordinal
        );
        assert_eq!(
            observer_prefix.next_global_ordinal,
            cpu_prefix.next_global_ordinal
        );
        assert_eq!(
            row_pause.output_bytes + observer_prefix.output_bytes,
            cpu_prefix.output_bytes,
            "observed and CPU paths charge the same prefix bytes"
        );
        assert!(matches!(
            observer_prefix.state,
            fsl_eval::simulation::NativeExpansionPageState::More
        ));
        assert!(row_pause.events.iter().all(|event| matches!(
        event,
        NativeExpansionPageEvent::Candidate(candidate)
            if candidate.disposition
                == fsl_eval::simulation::NativeExpansionCandidateDisposition::PreconditionRejected
    )));
        let sentinel_page = session.next_page(1, u64::MAX, u64::MAX);
        assert!(sentinel_page.events.is_empty());
        assert!(matches!(
            sentinel_page.state,
            fsl_eval::simulation::NativeExpansionPageState::Stopped(ref stop)
                if matches!(
                    stop.error,
                    fsl_eval::simulation::NativeExpansionError::Provider(provider)
                        if provider.failure == NativeKernelProviderFailure::Backend
                            && stop.global_ordinal == Some(NativeRowOrdinal(357))
                )
        ));
        assert_eq!(sentinel_page.next_global_ordinal, NativeRowOrdinal(357));
        drop(session);
    }
    assert!(
        observer.verified_sentinel,
        "CUDA accepts the rank-256 sentinel"
    );
    assert!(!range.is_complete());
}

#[test]
fn finite_integer_literal_outside_field_interval_folds_comparison_exactly() {
    let model = Model {
        package: "test/native-out-of-domain-literal",
        alias: "M",
        object: "Cell",
        population: "Cells",
        symmetric: false,
        fields: vec![Field {
            name: "count",
            range: Some((-2, -1)),
        }],
        operations: vec![Operation {
            name: "step",
            modifies: &["count"],
        }],
    };
    let body = "pre CanStep using v on M::Cell::step { self.count < 0 }\n\
        temporal NativeOracle using t over (c: M::Cell) on origin { always holds(c.count < 0) }\n";
    let cell: [Object<'_>; 1] = [("x", &[("count", -2)])];
    let world = World::with_profiles(
        model,
        "profile t = \"filament.temporal.infinite-trace/v1\";\n",
        body,
        &[&cell],
    );
    let subject = world.subject(&["x"]);
    let root = TestRoot::new();
    let mut ctx = root.exec();
    let system = fsl_eval::simulation::model::ModelSystem::new(subject.simulation, &mut ctx)
        .expect("the finite integer field admits a model system");
    let ir = system
        .native_model_ir(&ctx, &mut || Ok::<(), std::convert::Infallible>(()))
        .expect("the checked finite IR exports")
        .expect("the model has a packed layout");
    let precondition = &ir.operations[0].preconditions[0];
    assert_eq!(
        precondition.nodes[precondition.root as usize].expression,
        fsl_eval::simulation::NativeExpression::Literal(
            fsl_eval::simulation::NativeLiteral::Boolean(true)
        ),
        "every admitted count is below the out-of-domain literal"
    );
}

#[derive(Debug, Default)]
struct AdmissionProbe {
    actions: std::sync::atomic::AtomicU64,
    predicates: std::sync::atomic::AtomicU64,
    positions_ready: std::sync::atomic::AtomicU64,
}

impl AdmissionProbe {
    fn compiled_actions(&self) -> u64 {
        self.actions.load(std::sync::atomic::Ordering::Relaxed)
    }

    fn compiled_predicates(&self) -> u64 {
        self.predicates.load(std::sync::atomic::Ordering::Relaxed)
    }
}

impl fsl_eval::simulation::model::NativeExecutionProbe for AdmissionProbe {
    fn scalar_ready(&self, actions: u32, _: u32) {
        self.positions_ready
            .fetch_add(u64::from(actions), std::sync::atomic::Ordering::Relaxed);
    }

    fn preparing(&self) {
        panic!("whole-model preparation is retired");
    }

    fn prepared(&self, _: &str, _: u64, _: u64) {
        panic!("whole-model preparation is retired");
    }

    fn expanded(&self, _: u64, _: usize) {
        panic!("whole-model expansion is retired");
    }

    fn borrowed_operation(&self, compiled: bool) {
        if compiled {
            self.actions
                .fetch_add(1, std::sync::atomic::Ordering::Relaxed);
        }
    }

    fn borrowed_predicate(&self, compiled: bool) {
        if compiled {
            self.predicates
                .fetch_add(1, std::sync::atomic::Ordering::Relaxed);
        }
    }
}

#[derive(Debug)]
struct CancelOnCompiledAction {
    cancel: Cancel,
    expansions: std::sync::atomic::AtomicU64,
}

impl fsl_eval::simulation::model::NativeExecutionProbe for CancelOnCompiledAction {
    fn preparing(&self) {}

    fn prepared(&self, _: &str, _: u64, _: u64) {}

    fn expanded(&self, _: u64, _: usize) {}

    fn borrowed_operation(&self, compiled: bool) {
        assert!(compiled);
        self.expansions
            .fetch_add(1, std::sync::atomic::Ordering::Relaxed);
        self.cancel.cancel(filament_exact::CancelCause::Requested);
    }
}

fn invariant_run(
    world: &World,
    workers: usize,
    limits: ModelCheckLimits,
    compiled: bool,
) -> fsl_replay::ModelCheckOutcome {
    invariant_with_expansion_bound(world, workers, limits, compiled, None)
}

fn assert_counterexample_replays(
    world: &World,
    counterexample: &fsl_replay::TemporalCounterexample,
) {
    replay_for_keys(world, counterexample, &["x"]);
}

fn replay_for_keys(
    world: &World,
    counterexample: &fsl_replay::TemporalCounterexample,
    keys: &[&str],
) {
    let subject = world.subject(keys);
    let root = TestRoot::new();
    let mut ctx = root.exec();
    let system = fsl_eval::simulation::model::ModelSystem::new(subject.simulation, &mut ctx)
        .expect("the reference model admits for replay");
    let mut initial = system.initial_iter();
    let mut state = None;
    for _ in 0..=counterexample.initial_state {
        state = Some(
            initial
                .next_with(&mut ctx)
                .expect("the witness retains its original root index")
                .expect("reference initial state builds"),
        );
    }
    let mut state = state.expect("the witness has an initial state");
    for step in &counterexample.prefix {
        let expansion = system
            .successors(&state, &mut ctx)
            .expect("every witness prefix state expands");
        state = expansion
            .successors
            .into_iter()
            .find_map(|(transition, successor)| {
                if transition != step.transition {
                    return None;
                }
                let (_, state_key) = system
                    .state_key(&successor, system.identity_limits(), &ctx)
                    .ok()?;
                (state_key == step.post_state).then_some(successor)
            })
            .expect("the ordered transition and exact post-state replay");
    }
}

fn assert_same_model_check_verdict(
    expected: &fsl_replay::ModelCheckOutcome,
    actual: &fsl_replay::ModelCheckOutcome,
    context: &str,
) {
    match (expected, actual) {
        (
            fsl_replay::ModelCheckOutcome::Holds { .. }
            | fsl_replay::ModelCheckOutcome::HoldsReduced { .. },
            fsl_replay::ModelCheckOutcome::Holds { .. }
            | fsl_replay::ModelCheckOutcome::HoldsReduced { .. },
        ) => {}
        (
            fsl_replay::ModelCheckOutcome::Violated {
                counterexample: expected,
                ..
            },
            fsl_replay::ModelCheckOutcome::Violated {
                counterexample: actual,
                ..
            },
        ) => {
            assert_eq!(
                actual.initial_state, expected.initial_state,
                "{context}: counterexample root identity"
            );
            assert_eq!(
                actual.prefix, expected.prefix,
                "{context}: counterexample canonical action prefix and exact state keys"
            );
        }
        (
            fsl_replay::ModelCheckOutcome::Stopped { stop: expected, .. },
            fsl_replay::ModelCheckOutcome::Stopped { stop: actual, .. },
        ) => assert_eq!(actual, expected, "{context}: typed stop"),
        _ => panic!("{context}: semantic verdict differs: expected {expected:?}, got {actual:?}"),
    }
}

fn invariant_with_expansion_bound(
    world: &World,
    workers: usize,
    limits: ModelCheckLimits,
    compiled: bool,
    bound: Option<u64>,
) -> fsl_replay::ModelCheckOutcome {
    invariant_with_expansion_bound_observed(world, workers, limits, compiled, bound).0
}

fn invariant_with_expansion_bound_observed(
    world: &World,
    workers: usize,
    limits: ModelCheckLimits,
    compiled: bool,
    bound: Option<u64>,
) -> (
    fsl_replay::ModelCheckOutcome,
    std::sync::Arc<AdmissionProbe>,
) {
    invariant_for_keys(world, workers, limits, compiled, bound, &["x"])
}

fn invariant_for_keys(
    world: &World,
    workers: usize,
    limits: ModelCheckLimits,
    compiled: bool,
    bound: Option<u64>,
    keys: &[&str],
) -> (
    fsl_replay::ModelCheckOutcome,
    std::sync::Arc<AdmissionProbe>,
) {
    let probe = std::sync::Arc::new(AdmissionProbe::default());
    let mut subject = world.subject(keys);
    subject.simulation.input = subject.simulation.input.with_independent_evidence(false);
    if let Some(bound) = bound {
        subject.simulation.limits.expansion.max_candidates = bound;
    }
    subject.simulation.input = subject.simulation.input.with_native_probe(probe.clone());
    if compiled {
        subject.simulation.input = subject
            .simulation
            .input
            .with_native_kernel_compiler(std::sync::Arc::new(fsl_jit::NativeModelCompiler))
            .with_independent_evidence(false);
    }
    let invariant = world
        .package
        .checked()
        .state_clauses()
        .iter()
        .find(|clause| clause.name() == "Safe")
        .expect("checked invariant");
    let result = check_model(
        ModelCheckRequest {
            subject,
            workers,
            temporal_clock_selections: &[],
            fingerprint: None,
            spill_memory_ceiling_bytes: None,
            item: ModelCheckItem::Invariant {
                clause: fsl_replay::InvariantClause::of(invariant),
            },
            max_depth: None,
            limits,
            reductions: Reductions::default(),
            smt_encoding: Default::default(),
            smt_run: Default::default(),
        },
        &mut TestRoot::new().exec(),
    )
    .expect("checked invariant request");
    if !compiled {
        assert_eq!(probe.compiled_actions(), 0);
        assert_eq!(probe.compiled_predicates(), 0);
    }
    (result, probe)
}

#[test]
#[trace("FR-1070-AC-1", "FR-120-AC-29")]
fn simultaneous_alternatives_filter_rejects_without_losing_overlaps() {
    let model = Model {
        package: "test/native-simultaneous",
        alias: "M",
        object: "Cell",
        population: "Cells",
        symmetric: false,
        fields: ["f0", "f1"]
            .into_iter()
            .map(|name| Field {
                name,
                range: Some((0, 2)),
            })
            .collect(),
        operations: vec![Operation {
            name: "step",
            modifies: &["f0", "f1"],
        }],
    };
    let cell: [Object<'_>; 1] = [("x", &[("f0", 0), ("f1", 1)])];
    let world = World::new(
        model,
        concat!(
            "post Step using v on M::Cell::step { ",
            "(self.f0 = pre(self.f1) and self.f1 = pre(self.f0)) or ",
            "(pre(self.f0) = 0 and self.f0 = 1 and self.f1 = 0) or ",
            "(self.f1 = 2 and self.f0 = 2 and pre(self.f0) = 1) }\n",
            "invariant Safe using v on M::Cell at current { self.f0 <= 2 }\n",
        ),
        &[&cell],
    );
    let expected = invariant_run(&world, 1, ModelCheckLimits::default(), false);
    assert_eq!(expected.stats().product_states, 3);
    assert_eq!(expected.stats().product_edges, 4);
    for compiled in [false, true] {
        let limited = invariant_with_expansion_bound(
            &world,
            1,
            ModelCheckLimits::default(),
            compiled,
            Some(5),
        );
        let fsl_replay::ModelCheckOutcome::Stopped { stop, .. } = limited else {
            panic!("candidate bound was not enforced: {limited:?}");
        };
        assert_eq!(
            stop.cause,
            fsl_foundation::stop_record::StopCause::SearchLimit
        );
        assert_eq!(stop.setting, Some("expansion.max_candidates"));
        assert_eq!(stop.bound, Some(5));
    }
    for workers in [1, 2, 7] {
        let actual = invariant_run(&world, workers, ModelCheckLimits::default(), true);
        assert_same_model_check_verdict(&expected, &actual, "simultaneous alternatives");
    }
}

fn prepare_ordinary_invariant<'s, 'm>(
    system: &'s fsl_eval::simulation::model::ModelSystem<'m>,
    initial: &ModelSimState,
    claim: &str,
    eval: &mut EvalContext<'_>,
) -> fsl_eval::simulation::model::BorrowedRelation<'s, 'm> {
    let mut relation = system
        .borrowed_relation(initial, claim, eval)
        .unwrap()
        .unwrap();
    relation
        .prepare_invariant(initial, eval, &mut PreparationMeter)
        .unwrap();
    relation
}

#[derive(Debug)]
struct OrdinaryInvariantEdge {
    label: std::sync::Arc<[u8]>,
    key: Vec<u8>,
    packed: Vec<u8>,
    holds: bool,
}

fn compare_prepared_invariant_parent(
    system: &fsl_eval::simulation::model::ModelSystem<'_>,
    relation: &fsl_eval::simulation::model::BorrowedRelation<'_, '_>,
    parent: &ModelSimState,
    ordinal: NativeParentOrdinal,
    eval: &mut EvalContext<'_>,
) -> (Vec<OrdinaryInvariantEdge>, Vec<ModelSimState>) {
    use fsl_eval::simulation::model::BorrowedRelation;
    use fsl_eval::simulation::runtime_contract::{
        ActionKernel, ExpansionEvent, ExpansionScratch, ObservationContext, SuccessorSink,
    };

    struct Record<'a, 's, 'm> {
        relation: &'a BorrowedRelation<'s, 'm>,
        parent: NativeParentOrdinal,
        context: ObservationContext<'a>,
        edges: Vec<OrdinaryInvariantEdge>,
    }

    impl SuccessorSink for Record<'_, '_, '_> {
        type Error = ExpansionFailure;

        fn observes_disabled(&self) -> bool {
            false
        }

        fn observe(
            &mut self,
            event: ExpansionEvent<'_>,
            eval: &mut EvalContext<'_>,
        ) -> Result<(), Self::Error> {
            let (ExpansionEvent::Enabled(step) | ExpansionEvent::EnabledSelfLoop(step)) = event
            else {
                panic!("unexpected ordinary event: {event:?}");
            };
            assert!(step.is_successor_of_context(&self.context));
            let holds = self
                .relation
                .selected_step_invariant_finding(self.parent, step, eval)?
                .is_none();
            self.edges.push(OrdinaryInvariantEdge {
                label: step.encode_transition(eval).unwrap(),
                key: self
                    .relation
                    .canonical_key_bytes(step.post_state(), eval)
                    .unwrap(),
                packed: step.post_state().bytes().to_vec(),
                holds,
            });
            Ok(())
        }
    }

    let exact = system.successors(parent, eval).unwrap();
    let mut expected: Vec<_> = exact
        .successors
        .into_iter()
        .map(|(label, post)| {
            let label = system.shared_transition_key(&label).unwrap();
            let key = system
                .state_key(&post, system.identity_limits(), eval)
                .unwrap()
                .1;
            (label, key.as_bytes().to_vec(), post)
        })
        .collect();
    expected.sort_by(|(label, key, _), (other_label, other_key, _)| {
        (label, key).cmp(&(other_label, other_key))
    });
    let packed = system.pack_state(parent, eval).unwrap().unwrap();
    let edges = packed
        .with_row_view(|row| {
            let context = relation.context(ordinal, row).unwrap();
            let mut sink = Record {
                relation,
                parent: ordinal,
                context,
                edges: Vec::new(),
            };
            let summary = relation
                .expand(
                    row,
                    &context,
                    eval,
                    &mut ExpansionScratch::new(&mut []),
                    &mut sink,
                )
                .unwrap();
            assert_eq!(summary.enabled, !expected.is_empty());
            assert!(summary.candidates > 0 && !summary.finding);
            sink.edges
        })
        .unwrap();
    assert!(edges
        .iter()
        .map(|edge| (&edge.label, &edge.key))
        .eq(expected.iter().map(|(label, key, _)| (label, key))));
    (
        edges,
        expected.into_iter().map(|(_, _, post)| post).collect(),
    )
}

#[test]
#[trace("FR-1070-AC-1", "FR-1070-AC-3")]
fn ordinary_prepared_guard_reads_the_predecessor_before_writing() {
    let mut source = fsl_bench::mc::ring(1, 4, false, "");
    source
        .profiles
        .push_str("profile val = \"filament.value.complete/v1\";\n");
    source.body = concat!(
        "post Step using v on M::Cell::step { (pre(self.v) = 0 or pre(self.v) = 1) and self.v = 3 }\n",
        "invariant Safe using v on M::Cell at current { self.v != 3 }\n",
    ).to_owned();
    let world =
        fsl_bench::world::World::build_with_context(&source, &fsl_cst::ParserContext::new())
            .unwrap();
    let cancel = Cancel::new();
    let root = TestRoot::with_limits(fsl_foundation::setting::default_value_limits(), &cancel);
    let mut ctx = root.exec();
    let mut simulation = world.simulation();
    simulation.input = simulation
        .input
        .clone()
        .with_native_kernel_compiler(std::sync::Arc::new(fsl_jit::NativeModelCompiler));
    let system = fsl_eval::simulation::model::ModelSystem::new(simulation, &mut ctx).unwrap();
    let initial = &system.initial_states(&ctx).unwrap()[0];
    assert!(system
        .borrowed_relation(initial, "Unknown", &mut ctx)
        .unwrap()
        .is_none());
    let relation = prepare_ordinary_invariant(&system, initial, "Safe", &mut ctx);
    assert!(relation
        .root()
        .with_row_view(|row| relation.holds(row, &mut ctx))
        .unwrap()
        .unwrap());
    let (edges, posts) = compare_prepared_invariant_parent(
        &system,
        &relation,
        initial,
        NativeParentOrdinal(0),
        &mut ctx,
    );
    let [edge] = edges.as_slice() else {
        panic!("the original guard admits one row");
    };
    assert!(!edge.holds);
    let [post] = posts.as_slice() else {
        unreachable!()
    };
    let (edges, _) = compare_prepared_invariant_parent(
        &system,
        &relation,
        post,
        NativeParentOrdinal(1),
        &mut ctx,
    );
    assert!(edges.is_empty(), "the guard is false after the write");
    assert!(relation.packed_action_execution().0 || relation.packed_action_execution().1);
}

#[test]
#[trace("FR-1070-AC-1", "FR-1070-AC-3")]
fn ordinary_prepared_swap_reads_both_predecessor_fields() {
    let mut source = fsl_bench::mc::ring(1, 4, false, "");
    source.fields.push(("w".into(), source.fields[0].1.clone()));
    source.objects[0].1.push(("w".into(), 3));
    source.operations[0].modifies.push("w".into());
    source
        .profiles
        .push_str("profile val = \"filament.value.complete/v1\";\n");
    source.body = concat!(
        "post Step using v on M::Cell::step { self.v = pre(self.w) and pre(self.v) = self.w }\n",
        "invariant Safe using v on M::Cell at current { self.v < self.w }\n",
    )
    .into();
    let world =
        fsl_bench::world::World::build_with_context(&source, &fsl_cst::ParserContext::new())
            .unwrap();
    let cancel = Cancel::new();
    let root = TestRoot::with_limits(fsl_foundation::setting::default_value_limits(), &cancel);
    let mut ctx = root.exec();
    let mut simulation = world.simulation();
    simulation.input = simulation
        .input
        .clone()
        .with_native_kernel_compiler(std::sync::Arc::new(fsl_jit::NativeModelCompiler));
    let system = fsl_eval::simulation::model::ModelSystem::new(simulation, &mut ctx).unwrap();
    let initial = &system.initial_states(&ctx).unwrap()[0];
    let relation = prepare_ordinary_invariant(&system, initial, "Safe", &mut ctx);
    let (edges, posts) = compare_prepared_invariant_parent(
        &system,
        &relation,
        initial,
        NativeParentOrdinal(0),
        &mut ctx,
    );
    let [swapped] = edges.as_slice() else {
        panic!("the swap must emit one row");
    };
    assert!(!swapped.holds);
    assert_ne!(
        swapped.packed,
        relation.root().with_row_bytes(<[u8]>::to_vec).unwrap()
    );
    let [post] = posts.as_slice() else {
        unreachable!()
    };
    let (edges, _) = compare_prepared_invariant_parent(
        &system,
        &relation,
        post,
        NativeParentOrdinal(1),
        &mut ctx,
    );
    let [restored] = edges.as_slice() else {
        panic!("the second swap must restore the root");
    };
    assert!(restored.holds);
    assert_eq!(
        restored.packed,
        relation.root().with_row_bytes(<[u8]>::to_vec).unwrap()
    );
    assert!(relation.packed_action_execution().0 || relation.packed_action_execution().1);
}

#[test]
#[trace("FR-1070-AC-1", "FR-1070-AC-3")]
fn ordinary_prepared_cursor_preserves_a_successor_differing_above_bit_31() {
    let mut source = fsl_bench::mc::ring(1, 4, false, "");
    for i in 0..16 {
        let name = format!("a{i:02}");
        source
            .fields
            .insert(i, (name.clone(), source.fields[0].1.clone()));
        source.objects[0].1.push((name, 0));
    }
    source
        .profiles
        .push_str("profile val = \"filament.value.complete/v1\";\n");
    source.body = concat!(
        "post Step using v on M::Cell::step { pre(self.v) = 0 and self.v = 1 }\n",
        "invariant Safe using v on M::Cell at current { self.v = 0 }\n",
    )
    .into();
    let world =
        fsl_bench::world::World::build_with_context(&source, &fsl_cst::ParserContext::new())
            .unwrap();
    let cancel = Cancel::new();
    let root = TestRoot::with_limits(fsl_foundation::setting::default_value_limits(), &cancel);
    let mut ctx = root.exec();
    let mut simulation = world.simulation();
    simulation.input = simulation
        .input
        .clone()
        .with_native_kernel_compiler(std::sync::Arc::new(fsl_jit::NativeModelCompiler));
    let system = fsl_eval::simulation::model::ModelSystem::new(simulation, &mut ctx).unwrap();
    let initial = &system.initial_states(&ctx).unwrap()[0];
    let relation = prepare_ordinary_invariant(&system, initial, "Safe", &mut ctx);
    let (edges, _) = compare_prepared_invariant_parent(
        &system,
        &relation,
        initial,
        NativeParentOrdinal(0),
        &mut ctx,
    );
    let [edge] = edges.as_slice() else {
        panic!("the high-bit write must emit one row");
    };
    assert!(!edge.holds);
    let root_key = system
        .state_key(initial, system.identity_limits(), &ctx)
        .unwrap()
        .1;
    assert_ne!(root_key.as_bytes(), edge.key.as_slice());
    relation
        .root()
        .with_row_bytes(|parent| {
            let before = u64::from_le_bytes(parent.try_into().unwrap());
            let after = u64::from_le_bytes(edge.packed.as_slice().try_into().unwrap());
            let changed = before ^ after;
            assert_eq!(changed.count_ones(), 1);
            assert!(changed.trailing_zeros() >= 32);
        })
        .unwrap();
    assert!(relation.packed_action_execution().0 || relation.packed_action_execution().1);
    let invariant = world
        .package
        .checked()
        .state_clauses()
        .iter()
        .find(|clause| clause.name() == "Safe")
        .unwrap();
    let probe = std::sync::Arc::new(AdmissionProbe::default());
    let run = |compiled: bool| {
        let mut subject = world.subject();
        subject.simulation.input = subject.simulation.input.with_independent_evidence(false);
        if compiled {
            subject.simulation.input = subject
                .simulation
                .input
                .with_native_probe(probe.clone())
                .with_native_kernel_compiler(std::sync::Arc::new(fsl_jit::NativeModelCompiler));
        }
        let outcome = check_model(
            ModelCheckRequest {
                subject,
                workers: 1,
                temporal_clock_selections: &[],
                fingerprint: None,
                spill_memory_ceiling_bytes: None,
                item: ModelCheckItem::Invariant {
                    clause: fsl_replay::InvariantClause::of(invariant),
                },
                max_depth: None,
                limits: ModelCheckLimits::default(),
                reductions: Reductions::default(),
                smt_encoding: Default::default(),
                smt_run: Default::default(),
            },
            &mut TestRoot::new().exec(),
        )
        .unwrap();
        let fsl_replay::ModelCheckOutcome::Violated { counterexample, .. } = outcome else {
            panic!("high-bit change must violate Safe: {outcome:?}");
        };
        counterexample
    };
    let reference = run(false);
    let packed = run(true);
    assert_eq!(packed.prefix.len(), 1);
    assert_eq!(packed.initial_state, reference.initial_state);
    assert_eq!(packed.prefix, reference.prefix);
    assert!(probe.compiled_actions() > 0);
}

#[test]
#[trace("FR-1070-AC-1", "FR-1070-AC-3")]
fn ordinary_prepared_cursor_keeps_residual_writes_and_independent_claims() {
    for (post, other, count) in [
        ("true", "", 4),
        ("self.v = 1 or self.v = 2", "", 2),
        ("self.v = 1 and self.v = 1", "", 1),
        (
            "self.v = 1",
            "invariant Other using v on M::Cell at current { self.v = 0 }\n",
            1,
        ),
    ] {
        let mut source = fsl_bench::mc::ring(1, 4, false, "");
        source
            .profiles
            .push_str("profile val = \"filament.value.complete/v1\";\n");
        source.body = format!("post Step using v on M::Cell::step {{ {post} }}\ninvariant Safe using v on M::Cell at current {{ self.v != 3 }}\n");
        source.body.push_str(other);
        let world =
            fsl_bench::world::World::build_with_context(&source, &fsl_cst::ParserContext::new())
                .unwrap();
        let cancel = Cancel::new();
        let root = TestRoot::with_limits(fsl_foundation::setting::default_value_limits(), &cancel);
        let mut ctx = root.exec();
        let mut simulation = world.simulation();
        simulation.input = simulation
            .input
            .clone()
            .with_native_kernel_compiler(std::sync::Arc::new(fsl_jit::NativeModelCompiler));
        let system = fsl_eval::simulation::model::ModelSystem::new(simulation, &mut ctx).unwrap();
        let initial = &system.initial_states(&ctx).unwrap()[0];
        let safe = prepare_ordinary_invariant(&system, initial, "Safe", &mut ctx);
        let (edges, posts) = compare_prepared_invariant_parent(
            &system,
            &safe,
            initial,
            NativeParentOrdinal(0),
            &mut ctx,
        );
        assert_eq!(edges.len(), count, "{post}");
        if count > 1 {
            assert_eq!(safe.packed_action_execution(), (false, false), "{post}");
        }
        if !other.is_empty() {
            let other = prepare_ordinary_invariant(&system, initial, "Other", &mut ctx);
            assert_eq!(safe.root(), other.root());
            let [edge] = edges.as_slice() else {
                unreachable!()
            };
            assert!(edge.holds);
            let [successor] = posts.as_slice() else {
                unreachable!()
            };
            let successor = system.pack_state(successor, &ctx).unwrap().unwrap();
            assert!(!successor
                .with_row_view(|row| other.holds(row, &mut ctx))
                .unwrap()
                .unwrap());
        }
    }
}

#[test]
#[trace("FR-1070-AC-1", "FR-1070-AC-3")]
fn one_worker_invariant_commits_the_first_of_two_compiled_violations() {
    let model = Model {
        package: "test/native-scalar-packed-witness",
        alias: "M",
        object: "Cell",
        population: "Cells",
        symmetric: false,
        fields: vec![Field {
            name: "v",
            range: Some((0, 3)),
        }],
        operations: vec![
            Operation {
                name: "alpha",
                modifies: &["v"],
            },
            Operation {
                name: "beta",
                modifies: &["v"],
            },
        ],
    };
    let root_zero: [Object<'_>; 1] = [("x", &[("v", 0)])];
    let root_two: [Object<'_>; 1] = [("x", &[("v", 2)])];
    let world = World::new(
        model,
        concat!(
            "post Alpha using v on M::Cell::alpha { pre(self.v) = 2 and self.v = 1 }\n",
            "post Beta using v on M::Cell::beta { pre(self.v) = 2 and self.v = 3 }\n",
            "invariant Safe using v on M::Cell at current { self.v != 1 and self.v != 3 }\n",
        ),
        &[&root_zero, &root_two],
    );
    let invariant = world
        .package
        .checked()
        .state_clauses()
        .iter()
        .find(|clause| clause.name() == "Safe")
        .expect("checked invariant");
    let probe = std::sync::Arc::new(AdmissionProbe::default());
    let mut subject = world.subject(&["x"]);
    subject.simulation.input = subject
        .simulation
        .input
        .with_independent_evidence(false)
        .with_native_probe(probe.clone())
        .with_native_kernel_compiler(std::sync::Arc::new(fsl_jit::NativeModelCompiler));
    let result = check_model(
        ModelCheckRequest {
            subject,
            workers: 1,
            temporal_clock_selections: &[],
            fingerprint: None,
            spill_memory_ceiling_bytes: None,
            item: ModelCheckItem::Invariant {
                clause: fsl_replay::InvariantClause::of(invariant),
            },
            max_depth: None,
            limits: ModelCheckLimits::default(),
            reductions: Reductions::default(),
            smt_encoding: Default::default(),
            smt_run: Default::default(),
        },
        &mut TestRoot::new().exec(),
    )
    .expect("checked invariant request");
    let fsl_replay::ModelCheckOutcome::Violated { counterexample, .. } = result else {
        panic!("the packed successor reaches the violated invariant: {result:?}");
    };
    assert_eq!(counterexample.prefix.len(), 1);
    let reference = invariant_run(&world, 1, ModelCheckLimits::default(), false);
    let fsl_replay::ModelCheckOutcome::Violated {
        counterexample: reference_counterexample,
        ..
    } = reference
    else {
        panic!("the reference explorer finds the same invariant violation: {reference:?}");
    };
    assert_eq!(
        counterexample.initial_state, reference_counterexample.initial_state,
        "the scalar witness retains the source root identity"
    );
    assert_eq!(
        counterexample.prefix, reference_counterexample.prefix,
        "the scalar witness retains the same ordered actions and exact state keys"
    );
    assert_eq!(counterexample.initial_state, 1);
    assert_eq!(
        counterexample.prefix[0].transition.operation(),
        r#"{"node":"ix://test/native-scalar-packed-witness/Cell/alpha","package":"test/native-scalar-packed-witness"}"#
    );
    assert_counterexample_replays(&world, &counterexample);
    assert!(probe.compiled_actions() > 0);
    assert!(probe.compiled_predicates() > 0);
}

#[test]
#[trace("FR-1070-AC-1", "FR-1070-AC-3")]
fn compiled_root_finding_precedes_candidate_bound_and_initial_bound_stays_typed() {
    let model = Model {
        package: "test/native-scalar-root-bound",
        alias: "M",
        object: "Cell",
        population: "Cells",
        symmetric: false,
        fields: vec![Field {
            name: "v",
            range: Some((0, 4)),
        }],
        operations: vec![Operation {
            name: "step",
            modifies: &["v"],
        }],
    };
    let cell: [Object<'_>; 1] = [("x", &[("v", 0)])];
    let world = World::new(
        model,
        concat!(
            "post Step using v on M::Cell::step { pre(self.v) = 0 and self.v = 1 }\n",
            "invariant Safe using v on M::Cell at current { self.v != 0 }\n",
        ),
        &[&cell],
    );
    let (native, probe) = invariant_with_expansion_bound_observed(
        &world,
        1,
        ModelCheckLimits::default(),
        true,
        Some(0),
    );
    let reference =
        invariant_with_expansion_bound(&world, 1, ModelCheckLimits::default(), false, Some(0));
    let fsl_replay::ModelCheckOutcome::Violated {
        counterexample: native_counterexample,
        ..
    } = native
    else {
        panic!("a root violation precedes candidate expansion: {native:?}");
    };
    let fsl_replay::ModelCheckOutcome::Violated {
        counterexample: reference_counterexample,
        ..
    } = reference
    else {
        panic!("the reference reports the root violation: {reference:?}");
    };
    assert_eq!(native_counterexample.initial_state, 0);
    assert_eq!(
        native_counterexample.prefix,
        reference_counterexample.prefix
    );
    assert_counterexample_replays(&world, &native_counterexample);
    assert_eq!(
        probe.compiled_actions(),
        0,
        "the root finding precedes frame execution"
    );
    assert!(probe.compiled_predicates() > 0);

    let limits = ModelCheckLimits {
        limits: ExplorationLimits::default().with_max_states(0),
        ..ModelCheckLimits::default()
    };
    let stopped = invariant_run(&world, 1, limits, true);
    let fsl_replay::ModelCheckOutcome::Stopped { stop, .. } = stopped else {
        panic!("the initial root bound remains a typed stop: {stopped:?}");
    };
    assert_eq!(
        stop.cause,
        fsl_foundation::stop_record::StopCause::SearchLimit
    );
    assert_eq!(stop.setting, Some("model_check.max_states"));
    assert_eq!(stop.bound, Some(0));
}

#[test]
#[trace("FR-1070-AC-1", "FR-1070-AC-3", "FR-126-AC-5")]
fn compiled_frame_cancellation_stays_a_cancellation_stop() {
    check_compiled_frame_cancellation(0);
    check_compiled_frame_cancellation(1);
}

fn check_compiled_frame_cancellation(initial: i64) {
    let model = Model {
        package: "test/native-scalar-cancel",
        alias: "M",
        object: "Cell",
        population: "Cells",
        symmetric: false,
        fields: vec![Field {
            name: "v",
            range: Some((0, 4)),
        }],
        operations: vec![Operation {
            name: "step",
            modifies: &["v"],
        }],
    };
    let fields = [("v", initial)];
    let cell: [Object<'_>; 1] = [("x", &fields)];
    let world = World::new(
        model,
        concat!(
            "post Step using v on M::Cell::step { pre(self.v) = 0 and self.v = 1 }\n",
            "invariant Safe using v on M::Cell at current { self.v < 4 }\n",
        ),
        &[&cell],
    );
    let cancel = Cancel::new();
    let probe = std::sync::Arc::new(CancelOnCompiledAction {
        cancel: cancel.clone(),
        expansions: std::sync::atomic::AtomicU64::new(0),
    });
    let mut subject = world.subject(&["x"]);
    subject.simulation.input = subject
        .simulation
        .input
        .with_independent_evidence(false)
        .with_native_probe(probe.clone())
        .with_native_kernel_compiler(std::sync::Arc::new(fsl_jit::NativeModelCompiler));
    let invariant = world
        .package
        .checked()
        .state_clauses()
        .iter()
        .find(|clause| clause.name() == "Safe")
        .expect("checked invariant");
    let root = TestRoot::with_cancel(&cancel);
    let mut ctx = root.exec();
    let outcome = check_model(
        ModelCheckRequest {
            subject,
            workers: 1,
            temporal_clock_selections: &[],
            fingerprint: None,
            spill_memory_ceiling_bytes: None,
            item: ModelCheckItem::Invariant {
                clause: fsl_replay::InvariantClause::of(invariant),
            },
            max_depth: None,
            limits: ModelCheckLimits::default(),
            reductions: Reductions::default(),
            smt_encoding: Default::default(),
            smt_run: Default::default(),
        },
        &mut ctx,
    )
    .expect("the cancelled prepared search returns a typed outcome");
    let fsl_replay::ModelCheckOutcome::Stopped { stop, stats } = outcome else {
        panic!("the provider cancellation is not a semantic stop or verdict: {outcome:?}");
    };
    assert_eq!(
        stop.cause,
        fsl_foundation::stop_record::StopCause::Cancelled
    );
    assert_eq!(stop.setting, None);
    assert_eq!(stats.product_edges, 0);
    assert_eq!(
        probe.expansions.load(std::sync::atomic::Ordering::Relaxed),
        1
    );
}

#[test]
#[trace("FR-1070-AC-1", "FR-1070-AC-3")]
fn named_invariant_preserves_counterexample() {
    use crate::state_space_catalogue::{Case, Family};
    let case = Case::catalogue()
        .into_iter()
        .find(|case| case.family == Family::NoLock)
        .unwrap();
    let world = case.world_with(
        "invariant Safe using v on M::Cell at current { self.f0 = 0 or self.f1 = 0 }\n",
    );
    let complete = invariant_run(&world, 1, ModelCheckLimits::default(), false);
    assert!(matches!(
        complete,
        fsl_replay::ModelCheckOutcome::Violated { .. }
    ));
    let fsl_replay::ModelCheckOutcome::Violated {
        counterexample: complete_counterexample,
        ..
    } = &complete
    else {
        unreachable!("the checked invariant is violated")
    };
    for workers in [1, 2, 3, 4, 7, 8] {
        let actual = invariant_run(&world, workers, ModelCheckLimits::default(), true);
        let fsl_replay::ModelCheckOutcome::Violated {
            counterexample: actual_counterexample,
            ..
        } = &actual
        else {
            panic!("workers={workers}: expected the same invariant violation, got {actual:?}");
        };
        assert_eq!(
            actual_counterexample.initial_state, complete_counterexample.initial_state,
            "workers={workers}: the witness keeps its exact root identity"
        );
        assert_eq!(
            actual_counterexample.prefix, complete_counterexample.prefix,
            "workers={workers}: the witness keeps its canonical ordered actions and exact keys"
        );
        assert_counterexample_replays(&world, actual_counterexample);
    }
}

#[test]
#[trace("FR-1070-AC-1", "FR-951-AC-1")]
fn linked_invariant_preparation_preserves_optional_checked_evidence() {
    use fsl_analyze::analyze::{
        analyze_items, model_item, split_records, AnalyzeLimits, DeadlineSupply, ModelItem,
    };
    let model = Model {
        package: "test/native-invariant-closure",
        alias: "M",
        object: "Cell",
        population: "Cells",
        symmetric: false,
        fields: vec![Field {
            name: "f0",
            range: Some((0, 1)),
        }],
        operations: vec![Operation {
            name: "step",
            modifies: &["f0"],
        }],
    };
    let cell: [Object<'_>; 1] = [("x", &[("f0", 0)])];
    let world = World::new(
        model,
        concat!(
            "post Step using v on M::Cell::step { pre(self.f0) = 0 and self.f0 = 1 }\n",
            "invariant Safe using v on M::Cell at current { self.f0 <= 1 }\n",
        ),
        &[&cell],
    );
    let invariant = world
        .package
        .checked()
        .state_clauses()
        .iter()
        .find(|clause| clause.name() == "Safe")
        .unwrap();
    let engines = fsl_command::linked_engines().expect("linked product registry");
    for independent_evidence in [false, true] {
        let probe = std::sync::Arc::new(AdmissionProbe::default());
        let mut subject = world.subject(&["x"]);
        subject.simulation.input = subject
            .simulation
            .input
            .with_native_probe(probe.clone())
            .with_independent_evidence(independent_evidence);
        assert!(subject.simulation.input.native_kernel_compiler().is_none());
        let request = ModelCheckRequest {
            subject,
            workers: 1,
            temporal_clock_selections: &[],
            fingerprint: None,
            spill_memory_ceiling_bytes: None,
            max_depth: None,
            item: ModelCheckItem::Invariant {
                clause: fsl_replay::InvariantClause::of(invariant),
            },
            limits: ModelCheckLimits::default(),
            reductions: Default::default(),
            smt_encoding: Default::default(),
            smt_run: Default::default(),
        };
        let certificate = independent_evidence.then(|| {
            request
                .certificate_request(None, |subject| {
                    fsl_replay::checked_subject(&subject.simulation, Vec::new())
                })
                .expect("checked evidence request")
        });
        let item = ModelItem {
            request,
            evidence_mode: if independent_evidence {
                fsl_foundation::evidence::EvidenceMode::Checked
            } else {
                fsl_foundation::evidence::EvidenceMode::Off
            },
            certificate,
            stutter_closure: false,
            clocks: fsl_replay::SettlementClockSelection::RetainedNative,
            engines: Default::default(),
            value: crate::route::value_limits(),
            replay: Some(Err(fsl_replay::ReplayRefusal::Fault(
                filament_semantic_value::catalog::InternalFault::new(
                    "test",
                    "proof-replay-not-demanded",
                ),
            ))),
        };
        let root = TestRoot::new();
        let mut admission = crate::analyze_cli_support::output_admission_for_limits(
            &AnalyzeLimits::published(DeadlineSupply::Unbounded),
        );
        let records = analyze_items(
            &engines,
            vec![model_item(fsl_foundation::RequestIndex::new(0), item).unwrap()],
            &Cancel::new(),
            &root.exec(),
            fsl_replay::CertificationPolicy::AdmitAny,
            &mut admission,
        )
        .expect("settled analysis");
        let (records, witnesses) = split_records(records, &world.package, &root.exec());
        assert!(witnesses.is_empty());
        if independent_evidence {
            assert_eq!(probe.compiled_actions(), 0);
        } else {
            assert!(probe.compiled_actions() > 0);
        }
        let expected_certification = if independent_evidence {
            fsl_replay::Certification::Certified
        } else {
            fsl_replay::Certification::Uncertified
        };
        assert!(
            matches!(
                records[0].value(),
                fsl_replay::TerminalValue::Proved {
                    basis: fsl_replay::ProofBasis::Exhaustive,
                    certification,
                } if *certification == expected_certification
            ),
            "{:?}",
            records[0].value()
        );
    }
}

/// Match complete small arithmetic graphs and the first admission boundary
/// of every larger catalogue member, including its ordered error evidence.
#[test]
#[trace("FR-1070-AC-1", "FR-1070-AC-3")]
fn catalogue_native_admission_and_bounded_arithmetic() {
    use crate::state_space_catalogue::Case;
    for case in Case::catalogue() {
        eprintln!("checking {}", case.name);
        let world =
            case.world_with("invariant Safe using v on M::Cell at current { self.f0 >= 0 }\n");
        let complete = case.initial.len() <= 2;
        let limits = if complete {
            ModelCheckLimits::default()
        } else {
            ModelCheckLimits {
                limits: ExplorationLimits::default().with_max_transitions(1),
                ..ModelCheckLimits::default()
            }
        };
        let expected = invariant_run(&world, 1, limits, false);
        if complete {
            assert!(
                matches!(
                    &expected,
                    fsl_replay::ModelCheckOutcome::Holds { .. }
                        | fsl_replay::ModelCheckOutcome::HoldsReduced { .. }
                        | fsl_replay::ModelCheckOutcome::Violated { .. }
                ),
                "{}: the complete reference result must be decisive",
                case.name
            );
        } else {
            assert!(
                !matches!(
                    &expected,
                    fsl_replay::ModelCheckOutcome::Holds { .. }
                        | fsl_replay::ModelCheckOutcome::HoldsReduced { .. }
                ),
                "{}: a bounded reference prefix cannot claim a complete proof",
                case.name
            );
        }
        if complete {
            if let Some((states, edges)) = case.closed_form() {
                assert_eq!(
                    expected.stats().product_states as usize,
                    states,
                    "{}",
                    case.name
                );
                assert_eq!(
                    expected.stats().product_edges as usize,
                    edges,
                    "{}",
                    case.name
                );
            }
        }
        for workers in [1, 3, 8] {
            let actual = invariant_run(&world, workers, limits, true);
            assert_same_model_check_verdict(
                &expected,
                &actual,
                &format!("{} at {workers} workers", case.name),
            );
        }
    }
}

#[test]
#[trace("FR-1070-AC-1", "FR-1070-AC-3")]
fn scalar_fixed_receivers_keep_independent_keys_and_ordered_witnesses() {
    check_scalar_receivers(
        "post Step using v on M::Cell::step { pre(self.v) = 2 and self.v = 1 }\n",
    );
}

#[test]
#[trace("FR-1070-AC-1", "FR-1097-AC-9")]
fn scalar_explicit_preconditions_bind_each_receiver_and_require_both_guards() {
    check_scalar_receivers(concat!(
        "pre Live using v on M::Cell::step { self.v > 0 }\n",
        "pre Below using v on M::Cell::step { self.v < 3 }\n",
        "post Step using v on M::Cell::step { self.v = 1 }\n",
    ));
}

#[test]
#[trace("FR-1070-AC-2")]
fn prepared_imported_contracts_keep_exact_rejection() {
    use filament_semantic_value::checking::CheckMode;
    use serde_json::json;

    for kind in ["pre", "post"] {
        let model = Model {
            package: "test/native-contract",
            alias: "M",
            object: "Cell",
            population: "Cells",
            symmetric: false,
            fields: vec![Field {
                name: "v",
                range: Some((0, 3)),
            }],
            operations: vec![Operation {
                name: "step",
                modifies: &["v"],
            }],
        };
        let mut document: serde_json::Value = serde_json::from_slice(&model.document()).unwrap();
        let source = json!({
            "sourceIdentity": "ix://test/native-contract/spec", "path": "contract.fspec",
            "startLine": 3, "startColumn": 1
        });
        let cell = &mut document["types"][1];
        cell["operations"][0][kind] = json!(["Blocked"]);
        cell["clauses"] = json!([{
            "identity": "ix://test/native-contract/Cell/Blocked", "clauseId": "Blocked",
            "language": "filament", "text": "false",
            "origin": {"source": source}, "sourceSpan": source
        }]);
        let world = World::from_model_document(
            model,
            serde_json::to_vec(&document).unwrap(),
            "",
            concat!(
                "post Move using v on M::Cell::step { self.v = 1 }\n",
                "invariant Safe using v on M::Cell at current { self.v != 1 }\n"
            ),
            &[&[("x", &[("v", 0)])]],
            CheckMode::Linked,
        );
        let (expected, _) =
            invariant_for_keys(&world, 1, ModelCheckLimits::default(), false, None, &["x"]);
        let (actual, probe) =
            invariant_for_keys(&world, 1, ModelCheckLimits::default(), true, None, &["x"]);
        assert_eq!(
            std::mem::discriminant(&actual),
            std::mem::discriminant(&expected)
        );
        assert_eq!(
            actual.stats().product_states,
            expected.stats().product_states
        );
        assert_eq!(actual.stats().product_edges, actual.stats().stutter_edges);
        assert_eq!(actual.stats().product_edges, expected.stats().product_edges);
        assert!(probe.compiled_predicates() > 0);
    }
}

fn check_scalar_receivers(operation: &str) {
    for x in [0, 2, 3] {
        let model = Model {
            package: "test/native-scalar-receivers",
            alias: "M",
            object: "Cell",
            population: "Cells",
            symmetric: false,
            fields: vec![Field {
                name: "v",
                range: Some((0, 3)),
            }],
            operations: vec![Operation {
                name: "step",
                modifies: &["v"],
            }],
        };
        let first = [("v", x)];
        let root: [Object<'_>; 2] = [("y", &[("v", 2)]), ("x", &first)];
        let world = World::new(
            model,
            &format!("{operation}invariant Safe using v on M::Cell at current {{ self.v != 1 }}\n"),
            &[&root],
        );
        let keys = &["x", "y"];
        let run = |compiled| {
            invariant_for_keys(&world, 1, ModelCheckLimits::default(), compiled, None, keys)
        };
        let (reference, _) = run(false);
        let (actual, probe) = run(true);
        let fsl_replay::ModelCheckOutcome::Violated {
            counterexample: expected,
            ..
        } = reference
        else {
            panic!("reference finds the enabled receiver");
        };
        let fsl_replay::ModelCheckOutcome::Violated { counterexample, .. } = actual else {
            panic!("packed search must observe the violating receiver");
        };
        assert_eq!(counterexample.prefix.len(), 1);
        assert_eq!(counterexample.prefix, expected.prefix);
        replay_for_keys(&world, &counterexample, keys);
        assert!(probe.compiled_actions() > 0);
        let (reference, _) = invariant_for_keys(
            &world,
            1,
            ModelCheckLimits::default(),
            false,
            None,
            &["x", "y", "z"],
        );
        let (actual, _) = invariant_for_keys(
            &world,
            1,
            ModelCheckLimits::default(),
            true,
            None,
            &["x", "y", "z"],
        );
        assert_same_model_check_verdict(&reference, &actual, "an unoccupied universe slot");
    }
}

/// Exercise every reachable parent using the ordinary evaluator as the oracle.
/// No native compiler is installed. Capture labels only because this test
/// explicitly retains and compares every edge.
#[test]
#[trace("FR-1097-AC-9", "FR-1097-AC-10")]
fn borrowed_commit_matches_every_reference_edge_without_a_compiler() {
    use fsl_bench::field_fixture::{fixture, Family, Variant};
    compare_borrowed_edges(fixture(Family::TwoPhaseCommit, 2, Variant::Split), 18);
}

#[test]
#[trace("FR-1097-AC-9")]
fn borrowed_guard_and_simultaneous_writes_read_the_same_signed_parent() {
    let mut source = fsl_bench::mc::ring(1, 4, false, "");
    source.integers[0].1 = -1;
    source
        .fields
        .push(("previous".into(), source.fields[0].1.clone()));
    source.operations[0].modifies.push("previous".into());
    source.objects[0].1.push(("previous".into(), -1));
    source.body = concat!(
        "pre Live using v on M::Cell::step { self.v < 3 }\n",
        "post Move using v on M::Cell::step { ",
        "self.v = pre(self.v) + 1 and self.previous = pre(self.v) }\n",
        "invariant TypeSafety using v on M::Cell at current { ",
        "self.previous + 1 = self.v + 0 }\n",
    )
    .into();
    compare_borrowed_edges(source, 4);
}

#[test]
#[trace("FR-1097-AC-9")]
fn borrowed_advance_binds_each_receiver_to_its_own_fields() {
    let mut source = fsl_bench::mc::ring(2, 3, false, "");
    source.objects.reverse();
    source.body = concat!(
        "pre Live using v on M::Cell::step { self.v < 2 }\n",
        "post Move using v on M::Cell::step { self.v = pre(self.v) + 1 }\n",
        "invariant TypeSafety using v on M::Cell at current { self.v <= 2 }\n",
    )
    .into();
    compare_borrowed_edges(source, 9);
}

#[test]
#[trace("FR-1097-AC-9")]
fn borrowed_residual_keeps_two_distinct_successors_for_the_same_label() {
    let mut source = fsl_bench::mc::ring(1, 3, false, "");
    source.body = concat!(
        "post Move using v on M::Cell::step { self.v != pre(self.v) }\n",
        "invariant TypeSafety using v on M::Cell at current { self.v <= 2 }\n",
    )
    .into();
    compare_borrowed_positions(source, 3, 3);
}

#[test]
#[trace("FR-1097-AC-9")]
fn borrowed_failed_guard_does_not_enter_the_frame() {
    use fsl_eval::simulation::runtime_contract::{
        ActionKernel, ExpansionEvent, ExpansionScratch, SuccessorSink,
    };
    use fsl_eval::simulation::ExpansionFailure;

    let mut source = fsl_bench::mc::ring(1, 64, false, "");
    source.operations.push(fsl_bench::world::Operation {
        name: "blocked".into(),
        modifies: vec!["v".into()],
        parameters: vec![],
    });
    source.body = concat!(
        "pre Closed using v on M::Cell::blocked { self.v > 0 }\n",
        "post Advance using v on M::Cell::step { self.v = 1 }\n",
        "invariant TypeSafety using v on M::Cell at current { self.v <= 63 }\n",
    )
    .into();
    let world =
        fsl_bench::world::World::build_with_context(&source, &fsl_cst::ParserContext::new())
            .unwrap();
    let mut request = world.simulation();
    request.limits.expansion.max_candidates = 2;
    let root = TestRoot::new();
    let mut ctx = root.exec();
    let system = fsl_eval::simulation::model::ModelSystem::new(request, &mut ctx).unwrap();
    let initial = system.initial_states(&ctx).unwrap()[0].clone();
    let relation = system
        .borrowed_relation(&initial, "TypeSafety", &mut ctx)
        .unwrap()
        .unwrap();

    #[derive(Default)]
    struct Positions(Vec<(bool, u128)>);
    impl SuccessorSink for Positions {
        type Error = ExpansionFailure;

        fn observe(
            &mut self,
            event: ExpansionEvent<'_>,
            _eval: &mut fsl_eval::context::EvalContext<'_>,
        ) -> Result<(), Self::Error> {
            self.0.push(match event {
                ExpansionEvent::Disabled { occurrence } => (false, occurrence.ordinal().0),
                ExpansionEvent::Enabled(step) => (true, step.occurrence().ordinal().0),
                other => panic!("unexpected event {other:?}"),
            });
            Ok(())
        }
    }
    relation
        .root()
        .with_row_view(|row| {
            let context = relation.context(NativeParentOrdinal(0), row).unwrap();
            let mut choices = Vec::new();
            relation
                .visit_choices(&context, &mut ctx, |_, choice| {
                    choices.push(choice.occurrence().ordinal().0);
                    Ok(())
                })
                .unwrap();
            assert_eq!(choices, [64]);
            let mut sink = Positions::default();
            let mut scratch = ExpansionScratch::new(&mut []);
            let summary = relation
                .expand(row, &context, &mut ctx, &mut scratch, &mut sink)
                .unwrap();
            assert_eq!(summary.candidates, 2);
            assert_eq!(sink.0, [(false, 0), (true, 64)]);
        })
        .unwrap();
}

fn compare_borrowed_edges(source: fsl_bench::world::Model, expected_states: usize) {
    let positions = source.operations.len() * source.objects.len();
    compare_borrowed_positions(source, expected_states, positions);
}

fn compare_borrowed_positions(
    source: fsl_bench::world::Model,
    expected_states: usize,
    positions: usize,
) {
    use fsl_eval::simulation::runtime_contract::{
        ActionKernel, ExpansionEvent, ExpansionScratch, SuccessorSink,
    };
    use fsl_eval::simulation::ExpansionFailure;
    use std::collections::{BTreeSet, VecDeque};

    struct Edges<'a, 'b> {
        ctx: &'a EvalContext<'b>,
        edges: Vec<(Vec<u8>, Vec<u8>)>,
        positions: BTreeSet<u128>,
        enabled: Vec<u128>,
        disabled: Vec<fsl_eval::simulation::runtime_contract::ActionOccurrence>,
    }
    impl SuccessorSink for Edges<'_, '_> {
        type Error = ExpansionFailure;

        fn observe(
            &mut self,
            event: ExpansionEvent<'_>,
            _eval: &mut fsl_eval::context::EvalContext<'_>,
        ) -> Result<(), Self::Error> {
            let occurrence = match event {
                ExpansionEvent::Disabled { occurrence } => {
                    self.disabled.push(occurrence);
                    occurrence
                }
                ExpansionEvent::Enabled(step) | ExpansionEvent::EnabledSelfLoop(step) => {
                    if !step.arguments().is_empty() {
                        use fsl_eval::simulation::NativeRank;
                        let ordinal = step.occurrence().ordinal().0;
                        assert_eq!(step.arguments().len(), 2);
                        assert_eq!(ordinal % 2, 1);
                        assert_eq!(
                            step.argument_ranks(),
                            &[NativeRank::Present(ordinal / 2), NativeRank::Present(1)]
                        );
                    }
                    self.edges.push((
                        step.encode_transition(self.ctx).unwrap().to_vec(),
                        step.post_state().bytes().to_vec(),
                    ));
                    self.enabled.push(step.occurrence().ordinal().0);
                    step.occurrence()
                }
                other => panic!("unexpected Commit event {other:?}"),
            };
            assert!(self.positions.insert(occurrence.ordinal().0));
            Ok(())
        }
    }
    let world =
        fsl_bench::world::World::build_with_context(&source, &fsl_cst::ParserContext::new())
            .unwrap();
    let root = TestRoot::new();
    let mut ctx = root.exec();
    let keys = root.exec();
    let system =
        fsl_eval::simulation::model::ModelSystem::new(world.simulation(), &mut ctx).unwrap();
    let initial = system.initial_states(&ctx).unwrap()[0].clone();
    let relation = system
        .borrowed_relation(&initial, "TypeSafety", &mut ctx)
        .unwrap()
        .unwrap();
    let other = system
        .borrowed_relation(&initial, "TypeSafety", &mut ctx)
        .unwrap()
        .unwrap();
    let mut scratch = ExpansionScratch::new(&mut []);
    let mut seen = BTreeSet::new();
    let mut queue = VecDeque::from([initial]);
    while let Some(parent) = queue.pop_front() {
        let packed = system.pack_state(&parent, &ctx).unwrap().unwrap();
        let bytes = packed.with_row_bytes(|b| b.to_vec()).unwrap();
        if !seen.insert(bytes) {
            continue;
        }
        let ordinal = NativeParentOrdinal(seen.len() as u128);
        let oracle = system.successors(&parent, &mut ctx).unwrap();
        let mut actual = Edges {
            ctx: &keys,
            edges: Vec::new(),
            enabled: Vec::new(),
            disabled: Vec::new(),
            positions: BTreeSet::new(),
        };
        packed
            .with_row_view(|row| {
                assert_eq!(
                    relation.holds(row, &mut ctx).unwrap(),
                    oracle.findings.is_empty()
                );
                assert!(relation
                    .expand(
                        row,
                        &other.context(ordinal, row).unwrap(),
                        &mut ctx,
                        &mut scratch,
                        &mut actual
                    )
                    .is_err());
                if seen.len() == 2 {
                    relation
                        .root()
                        .with_row_view(|first| {
                            assert_ne!(first.bytes(), row.bytes());
                            let stale = relation.context(ordinal, first).unwrap();
                            assert!(relation
                                .expand(row, &stale, &mut ctx, &mut scratch, &mut actual)
                                .is_err());
                        })
                        .unwrap();
                }
                assert!(actual.positions.is_empty());
                let context = relation.context(ordinal, row).unwrap();
                let mut choices = Vec::new();
                relation
                    .visit_choices(&context, &mut ctx, |_, choice| {
                        choices.push(choice);
                        Ok(())
                    })
                    .unwrap();
                let summary = relation
                    .expand(row, &context, &mut ctx, &mut scratch, &mut actual)
                    .unwrap();
                for disabled in &actual.disabled {
                    assert!(relation.retained_label(*disabled, ordinal, &keys).is_err());
                }
                assert_eq!(summary.candidates, positions as u64);
                assert!(actual.positions.iter().copied().eq(0..positions as u128));
                assert_eq!(summary.enabled, !oracle.successors.is_empty());
                assert_eq!(choices.len(), actual.edges.len());
                for choice in choices {
                    let original_position = choice.occurrence().ordinal().0;
                    let expected = &actual.edges[actual
                        .enabled
                        .iter()
                        .position(|position| *position == original_position)
                        .expect("the original occurrence was published")];
                    let mut single = Edges {
                        ctx: &keys,
                        edges: Vec::new(),
                        enabled: Vec::new(),
                        disabled: Vec::new(),
                        positions: BTreeSet::new(),
                    };
                    let selected = relation
                        .execute_choice(
                            choice.clone(),
                            &context,
                            &mut ctx,
                            &mut scratch,
                            &mut single,
                        )
                        .unwrap();
                    assert_eq!(selected.candidates, 1);
                    assert_eq!(single.positions, BTreeSet::from([original_position]));
                    assert_eq!(single.edges.as_slice(), std::slice::from_ref(expected));
                    let retained = relation
                        .retained_label(choice.occurrence(), ordinal, &keys)
                        .unwrap();
                    assert_eq!(retained.key.as_ref(), expected.0.as_slice());
                    let other_visit = relation.context(ordinal, row).unwrap();
                    assert!(relation
                        .execute_choice(choice, &other_visit, &mut ctx, &mut scratch, &mut single)
                        .is_err());
                }
            })
            .unwrap();
        let mut expected = Vec::new();
        for (label, state) in oracle.successors {
            let post = system.pack_state(&state, &ctx).unwrap().unwrap();
            expected.push((
                system.shared_transition_key(&label).unwrap().to_vec(),
                post.with_row_bytes(|b| b.to_vec()).unwrap(),
            ));
            queue.push_back(state);
        }
        expected.sort();
        if source.objects.len() > 1 {
            // The two-receiver fixture supplies c1 before c0. Their ASCII
            // labels have the same order as the raw receiver identities.
            assert_eq!(actual.edges, expected);
        }
        actual.edges.sort();
        assert_eq!(actual.edges, expected);
    }
    assert_eq!(seen.len(), expected_states);
    drop(relation);
    drop(other);

    let original = system.initial_states(&ctx).unwrap()[0].clone();
    let independent =
        fsl_eval::simulation::model::ModelSystem::new(world.simulation(), &mut ctx).unwrap();
    let foreign = independent.successors(&original, &mut ctx).unwrap();
    let foreign_post = &foreign.successors[0].1;
    for owner in [&system, &independent] {
        assert!(owner
            .borrowed_relation(foreign_post, "TypeSafety", &mut ctx)
            .unwrap()
            .is_none());
    }
    let replaced = system
        .with_initial_states(
            [(
                original.state().clone(),
                original.required_anchor().unwrap().clone(),
            )],
            &ctx,
        )
        .unwrap();
    assert!(replaced
        .borrowed_relation(&original, "TypeSafety", &mut ctx)
        .unwrap()
        .is_none());
    let new_root = &replaced.initial_states(&ctx).unwrap()[0];
    assert!(replaced
        .borrowed_relation(new_root, "TypeSafety", &mut ctx)
        .unwrap_or_else(|error| panic!("replacement root preparation failed: {error:?}"))
        .is_some());
}

#[test]
#[trace("FR-1097-AC-9")]
fn borrowed_commit_detects_an_invalid_initial_participant() {
    use fsl_bench::field_fixture::{fixture, Family, Variant};
    let root = TestRoot::new();
    let mut ctx = root.exec();
    let mut invalid = fixture(Family::TwoPhaseCommit, 2, Variant::Split);
    let participant = invalid.objects[0]
        .1
        .iter_mut()
        .find(|(field, _)| field == "participant0")
        .unwrap();
    participant.1 = 2;
    let bad_world =
        fsl_bench::world::World::build_with_context(&invalid, &fsl_cst::ParserContext::new())
            .unwrap();
    let bad =
        fsl_eval::simulation::model::ModelSystem::new(bad_world.simulation(), &mut ctx).unwrap();
    let initial = bad.initial_states(&ctx).unwrap()[0].clone();
    let relation = bad
        .borrowed_relation(&initial, "TypeSafety", &mut ctx)
        .unwrap()
        .unwrap();
    assert!(!relation
        .root()
        .with_row_view(|row| relation.holds(row, &mut ctx))
        .unwrap()
        .unwrap());
    assert!(!bad
        .successors(&initial, &mut ctx)
        .unwrap()
        .findings
        .is_empty());
}

#[test]
#[trace("FR-120-AC-5", "FR-1097-AC-10")]
fn borrowed_selected_invariant_is_independent_of_ordered_findings() {
    let mut source = fsl_bench::mc::ring(2, 3, false, "");
    source.objects.reverse();
    source.body = concat!(
        "post Move using v on M::Cell::step { self.v = 1 }\n",
        "invariant Zed using v on M::Cell at current { self.v > 1 }\n",
        "invariant Selected using v on M::Cell at current { self.v <= 1 }\n",
        "invariant Alpha using v on M::Cell at current { self.v != 0 }\n",
    )
    .into();
    let world =
        fsl_bench::world::World::build_with_context(&source, &fsl_cst::ParserContext::new())
            .unwrap();
    let root = TestRoot::new();
    let mut ctx = root.exec();
    let system =
        fsl_eval::simulation::model::ModelSystem::new(world.simulation(), &mut ctx).unwrap();
    let initial = system.initial_states(&ctx).unwrap()[0].clone();
    let relation = system
        .borrowed_relation(&initial, "Selected", &mut ctx)
        .unwrap()
        .unwrap();
    let oracle = system.successors(&initial, &mut ctx).unwrap();
    assert_eq!(oracle.findings.len(), 4);
    assert!(relation
        .root()
        .with_row_view(|row| relation.holds(row, &mut ctx))
        .unwrap()
        .unwrap());
    let mut actual = Vec::new();
    relation
        .visit_root_findings(&mut ctx, |finding| {
            actual.push(finding);
            Ok(())
        })
        .unwrap();
    assert!(system
        .findings_equal(&actual, &oracle.findings, ctx.bounds(), ctx.builder())
        .unwrap());
}

#[test]
#[trace("FR-1097-AC-9")]
fn borrowed_argument_choices_recover_typed_labels_and_post_states() {
    let mut source = fsl_bench::mc::ring(1, 3, false, "");
    source.operations[0].parameters = vec![
        ("destination".into(), source.fields[0].1.clone()),
        ("allowed".into(), fsl_bench::world::BOOLEAN.into()),
    ];
    source.body = concat!(
        "pre Live using v on M::Cell::step { allowed and destination != self.v }\n",
        "post Move using v on M::Cell::step { self.v = destination }\n",
        "invariant TypeSafety using v on M::Cell at current { self.v <= 2 }\n",
    )
    .into();
    compare_borrowed_positions(source, 3, 6);
}

#[path = "native_model_oracle/arithmetic.rs"]
mod arithmetic;

#[test]
#[trace("FR-1097-AC-8")]
fn discovery_rejects_a_step_from_another_relation_on_the_same_row() {
    use fsl_bench::field_fixture::{fixture, Family, Variant};
    use fsl_engine_kernel::model_check::runtime_contract::{Insertion, StoreErrorCode};
    use fsl_engine_kernel::model_check::store::ExactStateStore;
    use fsl_eval::simulation::runtime_contract::{
        ActionKernel, ExpansionEvent, ExpansionScratch, StepRef, SuccessorSink,
    };
    use fsl_eval::simulation::ExpansionFailure;

    struct Sink<F>(F);
    impl<F: FnMut(StepRef<'_>)> SuccessorSink for Sink<F> {
        type Error = ExpansionFailure;

        fn observe(
            &mut self,
            event: ExpansionEvent<'_>,
            _eval: &mut fsl_eval::context::EvalContext<'_>,
        ) -> Result<(), Self::Error> {
            if let ExpansionEvent::Enabled(step) | ExpansionEvent::EnabledSelfLoop(step) = event {
                (self.0)(step);
            }
            Ok(())
        }
    }

    let source = fixture(Family::TwoPhaseCommit, 2, Variant::Split);
    let world =
        fsl_bench::world::World::build_with_context(&source, &fsl_cst::ParserContext::new())
            .unwrap();
    let root = TestRoot::new();
    let mut ctx = root.exec();
    let system =
        fsl_eval::simulation::model::ModelSystem::new(world.simulation(), &mut ctx).unwrap();
    let initial = system.initial_states(&ctx).unwrap()[0].clone();
    let owning = system
        .borrowed_relation(&initial, "TypeSafety", &mut ctx)
        .unwrap()
        .unwrap();
    let foreign = system
        .borrowed_relation(&initial, "TypeSafety", &mut ctx)
        .unwrap()
        .unwrap();

    owning
        .root()
        .with_row_view(|row| {
            let mut store = ExactStateStore::<Box<[u8]>>::for_relation(8, owning.discovery_key());
            let Insertion::New(root) = store
                .discover_root(row.bytes(), || Ok(Box::from(row.bytes())))
                .unwrap()
            else {
                panic!("the original root must publish");
            };
            let mut rejected = 0;
            let mut sink = Sink(|step: StepRef<'_>| {
                let refusal = store
                    .discover_step(
                        root,
                        row.bytes(),
                        step.post_state().bytes(),
                        row,
                        step,
                        || panic!("foreign step must refuse before retention"),
                    )
                    .unwrap_err();
                assert_eq!(refusal.code, StoreErrorCode::UnknownId);
                rejected += 1;
            });
            foreign
                .expand(
                    row,
                    &foreign.context(NativeParentOrdinal(0), row).unwrap(),
                    &mut ctx,
                    &mut ExpansionScratch::new(&mut []),
                    &mut sink,
                )
                .unwrap();
            assert!(rejected > 0);
            assert_eq!(store.len(), 1);
        })
        .unwrap();
}
