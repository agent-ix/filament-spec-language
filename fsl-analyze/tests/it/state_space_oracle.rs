// SPDX-License-Identifier: AGPL-3.0-or-later
//! Differential state and edge counts over the shared independent catalogue.

use crate::route::TestRoot;
use fsl_analyze::model_check::{check_model, ModelCheckRequest};
use fsl_eval::simulation::ExplorationLimits;
use fsl_replay::{ModelCheckItem, ModelCheckLimits};
use fsl_route::reductions::Reductions;
use std::sync::atomic::{AtomicUsize, Ordering};
use std::sync::Arc;

use crate::state_space_catalogue::{Case, Family};
use crate::state_space_oracle_support::{enumerate, Counts};

fn reference_counts(case: &Case) -> Counts {
    enumerate(case.initial.clone(), |state| case.successors(state))
}

fn engine_counts(case: &Case) -> Counts {
    let world = case.world();
    let root = TestRoot::new();
    let outcome = check_model(
        ModelCheckRequest {
            native_prepare_limits: Default::default(),
            fingerprint: None,
            spill_memory_ceiling_bytes: None,
            subject: world.subject(&["x"]),
            workers: 1,
            temporal_clock_selections: &[],
            item: ModelCheckItem::DeadlockFreedom,
            max_depth: None,
            limits: ModelCheckLimits::default(),
            reductions: Reductions::default(),
            smt_encoding: Default::default(),
            smt_run: Default::default(),
        },
        &mut root.exec(),
    )
    .expect("the finite graph is checked");
    let stats = outcome.stats();
    Counts {
        states: usize::try_from(stats.product_states).expect("small state count"),
        edges: usize::try_from(stats.product_edges).expect("small edge count"),
    }
}

#[derive(Debug)]
struct CountingNativeCompiler(Arc<AtomicUsize>);

impl fsl_eval::simulation::NativeKernelCompiler for CountingNativeCompiler {
    fn compile(
        &self,
        ir: fsl_eval::simulation::NativeModelIr,
        meter: &mut dyn fsl_eval::simulation::NativeKernelPreparationMeter,
    ) -> Result<
        Arc<dyn fsl_eval::simulation::NativeSuccessorKernel>,
        fsl_eval::simulation::NativeKernelCompileError,
    > {
        self.0.fetch_add(1, Ordering::Relaxed);
        fsl_eval::simulation::NativeKernelCompiler::compile(
            &fsl_jit::NativeModelCompiler,
            ir,
            meter,
        )
    }
}

fn check_case(
    case: &Case,
    workers: usize,
    native: bool,
    max_states: usize,
) -> (fsl_replay::ModelCheckOutcome, Arc<AtomicUsize>) {
    let world = case.world();
    let mut subject = world.subject(&["x"]);
    let compiler_calls = Arc::new(AtomicUsize::new(0));
    if native {
        subject.simulation.input = subject
            .simulation
            .input
            .clone()
            .with_native_kernel_compiler(Arc::new(CountingNativeCompiler(Arc::clone(
                &compiler_calls,
            ))));
    }
    let root = TestRoot::new();
    let outcome = check_model(
        ModelCheckRequest {
            native_prepare_limits: Default::default(),
            fingerprint: None,
            spill_memory_ceiling_bytes: None,
            subject,
            workers,
            temporal_clock_selections: &[],
            item: ModelCheckItem::DeadlockFreedom,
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
        },
        &mut root.exec(),
    )
    .expect("the model-check outcome is produced");
    (outcome, compiler_calls)
}

#[test]
fn compiled_native_expansion_matches_reference_for_workers_and_limit_stops() {
    let case = Case::catalogue()
        .into_iter()
        .find(|case| case.family == Family::CounterGrid && case.initial.len() == 2)
        .expect("the small two-dimensional counter case exists");

    for max_states in [usize::MAX, 1] {
        let (reference, reference_calls) = check_case(&case, 1, false, max_states);
        assert_eq!(reference_calls.load(Ordering::Relaxed), 0);
        for workers in [1, 4] {
            let (native, native_calls) = check_case(&case, workers, true, max_states);
            assert_eq!(native_calls.load(Ordering::Relaxed), 1);
            assert_eq!(
                format!("{native:?}"),
                format!("{reference:?}"),
                "native worker count {workers} and max_states {max_states}"
            );
        }
    }
}

fn counts(case: &Case) -> (Counts, Counts) {
    (reference_counts(case), engine_counts(case))
}

fn closed_form(case: &Case) -> Counts {
    let (states, edges) = case.closed_form().expect("closed form");
    Counts { states, edges }
}

fn assert_equal(actual: (Counts, Counts), expected: Counts, family: &str) {
    assert_eq!(
        actual.0, expected,
        "independent BFS and closed form: {family}"
    );
    assert_eq!(actual.1, expected, "engine and closed form: {family}");
}

#[test]
fn counter_grid_counts_match_closed_forms() {
    for case in Case::catalogue()
        .into_iter()
        .filter(|case| case.family == Family::CounterGrid)
    {
        assert_equal(counts(&case), closed_form(&case), &case.name);
    }
}

#[test]
fn wrapping_counter_and_token_ring_counts_match_closed_forms() {
    for case in Case::catalogue()
        .into_iter()
        .filter(|case| matches!(case.family, Family::WrappingCounter | Family::TokenRing))
    {
        assert_equal(counts(&case), closed_form(&case), &case.name);
    }
}

#[test]
fn bounded_buffer_counts_match_closed_forms() {
    for case in Case::catalogue()
        .into_iter()
        .filter(|case| case.family == Family::Buffer)
    {
        assert_equal(counts(&case), closed_form(&case), &case.name);
    }
}

#[test]
fn mutex_and_two_phase_commit_counts_match_the_enumerator() {
    for case in Case::catalogue().into_iter().filter(|case| {
        matches!(
            case.family,
            Family::Peterson
                | Family::FlagMutex
                | Family::TestAndSet
                | Family::NoLock
                | Family::TwoPhaseCommit
        )
    }) {
        let (reference, engine) = counts(&case);
        assert_eq!(engine, reference, "independent enumerator: {}", case.name);
    }
}

#[test]
fn dining_philosophers_counts_match_the_enumerator() {
    for case in Case::catalogue()
        .into_iter()
        .filter(|case| case.family == Family::Dining)
    {
        let (reference, engine) = counts(&case);
        assert_eq!(engine, reference, "independent enumerator: {}", case.name);
    }
}

#[test]
fn dropped_edge_mutations_are_detected_for_every_family() {
    let cases = Case::catalogue();
    for family in [
        Family::CounterGrid,
        Family::WrappingCounter,
        Family::TokenRing,
        Family::Buffer,
        Family::Peterson,
        Family::FlagMutex,
        Family::TestAndSet,
        Family::NoLock,
        Family::TwoPhaseCommit,
        Family::Dining,
    ] {
        let case = cases
            .iter()
            .find(|case| case.family == family)
            .expect("catalogue family exists");
        let reference = reference_counts(case);
        let mutated = engine_counts(&case.without_initial_transition());
        assert_ne!(reference, mutated, "dropped initial edge in {:?}", family);
        assert!(
            mutated.edges < reference.edges,
            "the mutated FSL relation explores fewer edges for {:?}",
            family
        );
    }
}
