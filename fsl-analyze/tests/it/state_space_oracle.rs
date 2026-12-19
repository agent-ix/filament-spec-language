// SPDX-License-Identifier: AGPL-3.0-or-later
//! Differential state and edge counts over the shared independent catalogue.

use filament_exact::Cancel;
use fsl_analyze::model_check::{check_model, ModelCheckRequest};
use fsl_analyze::test_context::TestRoot;
use fsl_replay::{ModelCheckItem, ModelCheckLimits};
use fsl_route::reductions::Reductions;

use crate::state_space_catalogue::{Case, Family};
use crate::state_space_oracle_support::{enumerate, Counts};

fn reference_counts(case: &Case) -> Counts {
    enumerate(case.initial.clone(), |state| case.successors(state))
}

fn engine_counts(case: &Case) -> Counts {
    let world = case.world();
    let cancel = Cancel::new();
    let root = TestRoot::with_cancel(&cancel);
    let outcome = check_model(
        ModelCheckRequest {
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
        &cancel,
        &root.exec(),
    )
    .expect("the finite graph is checked");
    let stats = outcome.stats();
    Counts {
        states: usize::try_from(stats.product_states).expect("small state count"),
        edges: usize::try_from(stats.product_edges).expect("small edge count"),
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
