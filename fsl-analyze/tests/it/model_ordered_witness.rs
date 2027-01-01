// SPDX-License-Identifier: AGPL-3.0-or-later
//! QSL-5118 ordered witnesses through the explorer-owned public handoff.

use fsl_engine_explicit::model_check::{
    check_model_retaining_system_with_accounting, ModelCheckRequest,
};
use fsl_eval::simulation::ExplorationLimits;
use fsl_foundation::budget::Budget;
use fsl_foundation::stop_record::StopCause;
use fsl_replay::{
    CallerLimits, InvariantClause, ModelCheckItem, ModelCheckLimits, ModelCheckOutcome,
};
use fsl_replay_base::model_check::outcome::RuntimeOutcome;
use ix_trace_rs::trace;
use serde_json::Value;

use crate::counter::{self, CounterStarts, CONTRACT};
use crate::route::TestRoot;

fn counter_value(key: &fsl_eval::simulation::StateKey) -> String {
    let state: Value = serde_json::from_slice(key.as_bytes()).expect("canonical state bytes");
    let fields = state["semantic"]["entries"][0]["value"]["entries"][0]["value"]["fields"]
        .as_array()
        .expect("the fixture counter record fields");
    let field = fields
        .iter()
        .find(|field| field["name"] == "value")
        .expect("the fixture Counter.value field");
    assert_eq!(field["value"]["type"], "integer", "canonical scalar type");
    field["value"]["value"]
        .as_str()
        .expect("canonical integer")
        .to_owned()
}

fn check_ordered<R>(
    roots: &[(&str, i64)],
    maximum: i64,
    max_depth: Option<usize>,
    inspect: impl FnOnce(fsl_engine_explicit::model_check::ModelBoundOutcome<'_>, &str) -> R,
) -> R {
    check_ordered_with_options(
        roots,
        maximum,
        max_depth,
        Default::default(),
        None,
        Default::default(),
        None,
        inspect,
    )
}

fn check_ordered_with_options<R>(
    roots: &[(&str, i64)],
    maximum: i64,
    max_depth: Option<usize>,
    limits: ModelCheckLimits,
    spill: Option<u64>,
    reductions: fsl_route::reductions::Reductions,
    retained_limit: Option<u64>,
    inspect: impl FnOnce(fsl_engine_explicit::model_check::ModelBoundOutcome<'_>, &str) -> R,
) -> R {
    let document = counter::document(false);
    let body = format!(
        "{CONTRACT}invariant Bounded using v on M::Counter at current {{ self.value <= {maximum} }}\n"
    );
    let package = counter::package(&document, &body);
    let mut documents = crate::shared_world::ModelDocuments::new(document);
    let initial = roots
        .iter()
        .map(|(name, value)| documents.start(name, &[("a", *value)]))
        .collect();
    let subject = counter::subject(&package, &documents, initial, &["a"]);
    let clause = package
        .checked()
        .state_clauses()
        .iter()
        .find(|clause| clause.name() == "Bounded")
        .expect("the invariant checks");
    let receiver = counter::reference(&package, &documents, "a");
    let cancel = filament_exact::Cancel::new();
    let route = TestRoot::with_cancel(&cancel);
    let mut ctx = route.exec();
    let caller = match retained_limit {
        Some(limit) => {
            CallerLimits::from_operands([format!("analysis.retained_bytes={limit}").as_str()])
                .expect("valid retained byte limit")
        }
        None => CallerLimits::default(),
    };
    let retained = Budget::from_settings(&caller, &cancel);
    let mut accounting = fsl_replay_base::outcome::accounting::ItemAccounting::new(
        fsl_foundation::RequestIndex::new(0),
        fsl_replay_base::outcome::accounting::AccountingSettlement::Result,
    );
    let run = check_model_retaining_system_with_accounting(
        ModelCheckRequest {
            subject,
            workers: 1,
            temporal_clock_selections: &[],
            item: ModelCheckItem::Invariant {
                clause: InvariantClause::of(clause),
            },
            max_depth,
            limits,
            fingerprint: None,
            spill_memory_ceiling_bytes: spill,
            reductions,
            smt_encoding: Default::default(),
            smt_run: Default::default(),
        },
        false,
        fsl_foundation::evidence::EvidenceMode::Off,
        &retained,
        None,
        &mut accounting,
        &mut ctx,
    )
    .expect("the exact model run completes");
    let receiver_text = fsl_eval::simulation::model::reference_canonical_text(&receiver)
        .expect("the fixture receiver encodes");
    let bound = match run.into_bound_outcome() {
        Ok(bound) => bound,
        Err(_) => panic!("the explorer issues an owner-bound outcome"),
    };
    inspect(bound, &receiver_text)
}

fn ordered_witness(roots: &[(&str, i64)]) -> fsl_replay::TemporalCounterexample {
    check_ordered(roots, 2, None, |bound, receiver_text| {
        let (_, claim, _, outcome) = bound.into_parts();
        assert!(claim.is_some());
        let RuntimeOutcome::Exploration(ModelCheckOutcome::Violated { counterexample, .. }) =
            outcome
        else {
            panic!("expected the selected concrete finding: {outcome:?}");
        };
        assert!(counterexample.prefix.iter().all(|step| {
            step.transition.receiver() == Some(receiver_text)
                && step.transition.arguments().is_empty()
        }));
        *counterexample
    })
}

fn assert_witness(witness: &fsl_replay::TemporalCounterexample, root: usize, states: &[&str]) {
    assert_eq!(witness.initial_state, root);
    assert!(witness.lasso.is_none());
    assert!(witness.over_binding.is_none());
    assert!(witness.fairness.is_empty());
    assert_eq!(witness.prefix.len(), states.len());
    assert!(witness.prefix.iter().all(|step| {
        step.transition.operation()
            == r#"{"node":"ix://test/counter/Counter/inc","package":"test/counter"}"#
    }));
    assert_eq!(
        witness
            .prefix
            .iter()
            .map(|step| counter_value(&step.post_state))
            .collect::<Vec<_>>(),
        states
    );
}

#[trace("FR-951-AC-2", "FR-127-AC-22")]
#[test]
fn explorer_handoff_keeps_the_ordered_concrete_witness() {
    assert_witness(&ordered_witness(&[("root", 0)]), 0, &["1", "2", "3"]);
}

#[trace("FR-951-AC-2", "FR-127-AC-22")]
#[test]
fn explorer_handoff_keeps_the_selected_multiple_root() {
    assert_witness(
        &ordered_witness(&[("root-zero", 0), ("root-one", 1)]),
        1,
        &["2", "3"],
    );
}

#[trace("FR-1097-AC-9", "FR-127-AC-22")]
#[test]
fn explorer_handoff_settles_all_roots_before_their_children() {
    assert_witness(
        &ordered_witness(&[("first-child-would-fail", 2), ("second-root-fails", 3)]),
        1,
        &[],
    );
}

#[trace("FR-1070-AC-17", "FR-126-AC-5", "FR-127-AC-22")]
#[test]
fn explorer_handoff_preserves_the_requested_depth_horizon() {
    use fsl_eval::simulation::model::{observe_product_boundaries, ProductRouteBoundary};
    use std::{cell::RefCell, rc::Rc};

    let boundaries = Rc::new(RefCell::new(Vec::new()));
    let observed = Rc::clone(&boundaries);
    observe_product_boundaries(
        move |event| observed.borrow_mut().push(event),
        || {
            check_ordered(&[("root", 0)], 2, Some(1), |bound, _| {
                let (_, _, _, outcome) = bound.into_parts();
                let RuntimeOutcome::Exploration(ModelCheckOutcome::BoundReached { depth, stats }) =
                    outcome
                else {
                    panic!("expected the requested horizon: {outcome:?}");
                };
                assert_eq!(depth, 1);
                assert_eq!(stats.product_states, 2);
                assert_eq!(stats.product_edges, 1);
            });
        },
    );
    let boundaries = boundaries.borrow();
    assert!(boundaries.contains(&ProductRouteBoundary::OrderedParent(1)));
    let started: Vec<_> = boundaries
        .iter()
        .filter_map(|event| match event {
            ProductRouteBoundary::BeforeExpansion(parent) => Some(*parent),
            _ => None,
        })
        .collect();
    assert_eq!(started, [0]);
}

#[trace("FR-126-AC-5", "FR-127-AC-22")]
#[test]
fn explorer_handoff_keeps_the_typed_search_limits() {
    for (limits, setting, bound, edges) in [
        (
            ExplorationLimits::default().with_max_states(2),
            "model_check.max_states",
            2,
            2,
        ),
        (
            ExplorationLimits::default().with_max_transitions(1),
            "model_check.max_transitions",
            1,
            1,
        ),
    ] {
        check_ordered_with_options(
            &[("root", 0)],
            3,
            None,
            ModelCheckLimits {
                limits,
                ..ModelCheckLimits::default()
            },
            None,
            Default::default(),
            None,
            |result, _| {
                let (_, _, _, outcome) = result.into_parts();
                let RuntimeOutcome::Exploration(ModelCheckOutcome::Stopped { stop, stats }) =
                    outcome
                else {
                    panic!("expected the {setting} stop: {outcome:?}");
                };
                assert_eq!(stop.cause, StopCause::SearchLimit);
                assert_eq!(stop.setting, Some(setting));
                assert_eq!(stop.bound, Some(bound));
                assert_eq!(stats.product_states, 2);
                assert_eq!(stats.product_edges, edges);
                assert_eq!(stats.depth, 1);
            },
        );
    }
}

#[trace("FR-255-AC-8", "FR-126-AC-26")]
#[test]
fn explorer_handoff_reserves_retained_bytes_before_the_first_root() {
    check_ordered_with_options(
        &[("root", 0)],
        2,
        None,
        Default::default(),
        None,
        Default::default(),
        Some(1),
        |bound, _| {
            let (_, _, _, outcome) = bound.into_parts();
            let RuntimeOutcome::Exploration(ModelCheckOutcome::Stopped { stop, stats }) = outcome
            else {
                panic!("a one-byte retained bound must stop before the first root: {outcome:?}");
            };
            assert_eq!(stop.cause, StopCause::StorageLimit);
            assert_eq!(stop.setting, Some("analysis.retained_bytes"));
            assert_eq!(stop.bound, Some(1));
            assert_eq!(stats.product_states, 0);
        },
    );
}

#[trace("FR-126-AC-34", "FR-127-AC-22")]
#[test]
fn explorer_handoff_preserves_the_spilled_counterexample() {
    use fsl_eval::simulation::model::{observe_product_boundaries, ProductRouteBoundary};
    use fsl_replay_base::model_check::spill::observe_scratch_removals_for_test;
    use std::{cell::Cell, rc::Rc};

    thread_local! {
        static SPILLED: Cell<u8> = const { Cell::new(0) };
    }
    struct ResetSpillObserver;
    impl Drop for ResetSpillObserver {
        fn drop(&mut self) {
            observe_scratch_removals_for_test(None);
        }
    }
    SPILLED.set(0);
    observe_scratch_removals_for_test(Some(|kind, path| {
        assert!(!path.exists());
        let bit = match kind {
            "seen-set" => 1,
            "frontier" => 2,
            _ => 0,
        };
        SPILLED.set(SPILLED.get() | bit);
    }));
    let _reset = ResetSpillObserver;
    let borrowed = Rc::new(Cell::new(false));
    let observed = Rc::clone(&borrowed);
    observe_product_boundaries(
        move |event| {
            if matches!(event, ProductRouteBoundary::BorrowedParent(_)) {
                observed.set(true);
            }
        },
        || {
            check_ordered_with_options(
                &[("root", 0)],
                2,
                None,
                Default::default(),
                Some(64 * 1024),
                Default::default(),
                None,
                assert_materialized_witness,
            )
        },
    );
    assert!(borrowed.get());
    assert_eq!(
        SPILLED.get(),
        3,
        "the exact seen index and FIFO both spilled"
    );
}

#[trace("FR-1097-AC-9", "FR-126-AC-26", "FR-127-AC-22")]
#[test]
fn explorer_handoff_preserves_the_partial_order_counterexample() {
    let reduced = fsl_route::reductions::Reductions {
        partial_order: true,
        ..Default::default()
    };
    check_ordered_with_options(
        &[("root", 0)],
        2,
        None,
        Default::default(),
        None,
        reduced.clone(),
        None,
        assert_materialized_witness,
    );
    check_ordered_with_options(
        &[("first-is-bad", 3), ("second-is-good", 0)],
        2,
        None,
        Default::default(),
        None,
        reduced,
        None,
        |bound, _| {
            let (_, _, _, outcome) = bound.into_parts();
            let (witness, stats) = match outcome {
                RuntimeOutcome::Exploration(
                    ModelCheckOutcome::ViolatedUnchecked {
                        counterexample,
                        stats,
                    }
                    | ModelCheckOutcome::Violated {
                        counterexample,
                        stats,
                    },
                ) => (counterexample, stats),
                other => panic!("expected the first root's violation: {other:?}"),
            };
            assert_witness(&witness, 0, &[]);
            assert_eq!(stats.product_states, 2);
            assert_eq!(stats.product_edges, 0);
        },
    );
}

fn assert_materialized_witness(
    bound: fsl_engine_explicit::model_check::ModelBoundOutcome<'_>,
    _: &str,
) {
    let (_, _, _, outcome) = bound.into_parts();
    let witness = match outcome {
        RuntimeOutcome::Exploration(
            ModelCheckOutcome::ViolatedUnchecked { counterexample, .. }
            | ModelCheckOutcome::Violated { counterexample, .. },
        ) => counterexample,
        other => panic!("expected a finite exact counterexample: {other:?}"),
    };
    assert_witness(&witness, 0, &["1", "2", "3"]);
}

#[trace("FR-951-AC-2", "FR-127-AC-22")]
#[test]
fn explorer_handoff_reports_ordinary_closure() {
    check_ordered(&[("root", 0)], 3, None, |bound, _| {
        let (_, claim, _, outcome) = bound.into_parts();
        assert!(claim.is_some());
        let stats = match outcome {
            RuntimeOutcome::Exhaustive { stats }
            | RuntimeOutcome::Exploration(ModelCheckOutcome::HoldsUnchecked { stats }) => stats,
            other => panic!("expected ordinary exact closure: {other:?}"),
        };
        assert_eq!(stats.product_states, 4);
    });
}
