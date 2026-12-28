// SPDX-License-Identifier: AGPL-3.0-or-later
//! Native and reference EN-1 parity over the admitted finite model catalogue.

use filament_checked::model::temporal::FormulaNodeId;
use fsl_analyze::model_check::{check_model, ModelCheckRequest};
use fsl_engine_explicit::model_check::{prepare_native_successors, NativePreparationRoute};
use fsl_eval::context::EvalContext;
use fsl_eval::model_subject::{AtomStop, ModelInstance, ModelLetters};
use fsl_eval::simulation::{
    model::{ModelSimState, ModelSystem},
    ExplorationLimits, NativeKernelCompileError, NativeKernelCompiler,
    NativeKernelPreparationMeter,
};
use fsl_eval::temporal::AtomReading;
use fsl_replay::{ModelCheckItem, ModelCheckLimits};
use fsl_route::reductions::Reductions;
use std::sync::atomic::{AtomicUsize, Ordering};
use std::sync::Arc;

use crate::route::TestRoot;
use crate::state_space_catalogue::{Case, Family};

const CLAIM: &str =
    "temporal NativeOracle using t over (c: M::Cell) on origin { always holds(c.f0 = 0) }\n";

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

#[derive(Debug)]
struct CountingNativeCompiler(Arc<AtomicUsize>);

impl NativeKernelCompiler for CountingNativeCompiler {
    fn compile(
        &self,
        ir: fsl_eval::simulation::NativeModelIr,
        meter: &mut dyn NativeKernelPreparationMeter,
    ) -> Result<Arc<dyn fsl_eval::simulation::NativeSuccessorKernel>, NativeKernelCompileError>
    {
        self.0.fetch_add(1, Ordering::Relaxed);
        NativeKernelCompiler::compile(&fsl_jit::NativeModelCompiler, ir, meter)
    }
}

fn checked_case(case: &Case) -> crate::graph_world::World {
    let world = case.world_with(CLAIM);
    assert_eq!(world.package.checked().temporal_clauses().len(), 1);
    world
}

fn outcome(
    case: &Case,
    workers: usize,
    native: bool,
    max_states: usize,
) -> (fsl_replay::ModelCheckOutcome, Arc<AtomicUsize>) {
    let world = checked_case(case);
    let mut subject = world.subject(&["x"]);
    let letters = CounterZeroLetters { world: &world };
    let calls = Arc::new(AtomicUsize::new(0));
    if native {
        subject.simulation.input = subject
            .simulation
            .input
            .clone()
            .with_native_kernel_compiler(Arc::new(CountingNativeCompiler(Arc::clone(&calls))));
    }
    let root = TestRoot::new();
    let request = ModelCheckRequest {
        native_prepare_limits: Default::default(),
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
        limits: ModelCheckLimits {
            limits: ExplorationLimits {
                max_states,
                ..ExplorationLimits::default()
            },
            ..ModelCheckLimits::default()
        },
        reductions: Reductions::default(),
        smt_encoding: Default::default(),
        smt_run: Default::default(),
    };
    if native {
        let mut ctx = root.exec();
        let system = ModelSystem::new(request.subject.simulation.clone(), &mut ctx)
            .expect("the direct native preparation probe admits the reference system");
        let route = prepare_native_successors(&request, &system, &mut ctx)
            .expect("the direct native preparation probe returns a route");
        assert_eq!(
            route,
            NativePreparationRoute::Native,
            "direct native preparation must admit {}: {route:?}",
            case.name,
        );
        calls.store(0, Ordering::Relaxed);
    }
    let result =
        check_model(request, &mut root.exec()).expect("the checked finite model produces a result");
    (result, calls)
}

fn assert_parity(case: &Case, workers: usize, max_states: usize) {
    eprintln!("case-start {} workers={workers} route=reference", case.name);
    let (reference, reference_calls) = outcome(case, workers, false, max_states);
    assert_eq!(reference_calls.load(Ordering::Relaxed), 0);
    eprintln!(
        "case-finish {} workers={workers} route=reference",
        case.name
    );
    eprintln!("case-start {} workers={workers} route=native", case.name);
    let (native, native_calls) = outcome(case, workers, true, max_states);
    assert_eq!(
        native_calls.load(Ordering::Relaxed),
        1,
        "the production check path must invoke the native compiler for {} at {workers} workers",
        case.name,
    );
    assert_eq!(
        format!("{native:?}"),
        format!("{reference:?}"),
        "result, ordered counterexample, or budget stop differs for {} at {workers} workers with max_states={max_states}",
        case.name,
    );
    eprintln!("case-finish {} workers={workers} route=native", case.name);
}

fn assert_family(family: Family) {
    let cases: Vec<_> = Case::catalogue()
        .into_iter()
        .filter(|case| case.family == family)
        .collect();
    assert!(
        !cases.is_empty(),
        "the family must be present in the catalogue"
    );
    for case in cases {
        for workers in [1, 2, 4] {
            assert_parity(&case, workers, usize::MAX);
        }
    }
}

#[test]
fn native_smallest_counter_grid_matches_reference_at_one_worker() {
    let case = Case::catalogue()
        .into_iter()
        .find(|case| case.name == "counter grid n=1,m=5")
        .expect("the smallest counter-grid case exists");
    assert_parity(&case, 1, usize::MAX);
}

#[test]
fn native_counter_grid_matches_reference_at_worker_counts() {
    assert_family(Family::CounterGrid);
}

#[test]
fn native_wrapping_counter_matches_reference_at_worker_counts() {
    assert_family(Family::WrappingCounter);
}

#[test]
fn native_token_ring_matches_reference_at_worker_counts() {
    assert_family(Family::TokenRing);
}

#[test]
fn native_buffer_matches_reference_at_worker_counts() {
    assert_family(Family::Buffer);
}

#[test]
fn native_peterson_mutex_matches_reference_at_worker_counts() {
    assert_family(Family::Peterson);
}

#[test]
fn native_flag_mutex_matches_reference_at_worker_counts() {
    assert_family(Family::FlagMutex);
}

#[test]
fn native_test_and_set_mutex_matches_reference_at_worker_counts() {
    assert_family(Family::TestAndSet);
}

#[test]
fn native_no_lock_matches_reference_at_worker_counts() {
    assert_family(Family::NoLock);
}

#[test]
fn native_two_phase_commit_matches_reference_at_worker_counts() {
    assert_family(Family::TwoPhaseCommit);
}

#[test]
fn native_dining_matches_reference_at_worker_counts() {
    assert_family(Family::Dining);
}

#[test]
fn native_budget_stop_matches_reference_at_worker_counts() {
    let case = Case::catalogue()
        .into_iter()
        .find(|case| case.family == Family::CounterGrid && case.initial.len() == 2)
        .expect("the small two-dimensional counter case exists");
    for workers in [1, 2, 4] {
        assert_parity(&case, workers, 1);
    }
}
