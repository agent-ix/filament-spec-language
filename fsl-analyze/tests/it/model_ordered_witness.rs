// SPDX-License-Identifier: AGPL-3.0-or-later
//! QSL-5118 ordered witnesses through the explorer-owned public handoff.

use fsl_engine_explicit::model_check::{
    check_model_retaining_system_with_accounting, ModelCheckRequest,
};
use fsl_foundation::budget::Budget;
use fsl_replay::{
    CallerLimits, InvariantClause, ModelCheckItem, ModelCheckLimits, ModelCheckOutcome,
};
use fsl_replay_base::model_check::outcome::RuntimeOutcome;
use ix_trace_rs::trace;
use serde_json::Value;

use crate::counter::{self, CounterStarts, CONTRACT};
use crate::route::TestRoot;

fn counter_values(value: &Value, found: &mut Vec<String>) {
    match value {
        Value::Object(members) => {
            if members.get("name").and_then(Value::as_str) == Some("value") {
                let scalar = &value["value"];
                if scalar["type"] == "integer" {
                    found.push(
                        scalar["value"]
                            .as_str()
                            .expect("canonical integer")
                            .to_owned(),
                    );
                }
            }
            for member in members.values() {
                counter_values(member, found);
            }
        }
        Value::Array(items) => {
            for item in items {
                counter_values(item, found);
            }
        }
        _ => {}
    }
}

fn counter_value(key: &fsl_eval::simulation::StateKey) -> String {
    let state: Value = serde_json::from_slice(key.as_bytes()).expect("canonical state bytes");
    let mut found = Vec::new();
    counter_values(&state, &mut found);
    let [value] = found.as_slice() else {
        panic!("one Counter.value in {state}");
    };
    value.clone()
}

fn check_ordered<R>(
    roots: &[(&str, i64)],
    maximum: i64,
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
    let retained = Budget::from_settings(&CallerLimits::default(), &cancel);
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
            max_depth: None,
            limits: ModelCheckLimits::default(),
            fingerprint: None,
            spill_memory_ceiling_bytes: None,
            reductions: Default::default(),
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
    check_ordered(roots, 2, |bound, receiver_text| {
        bound.with_parts(|_subject, _claim, _system, outcome, history| {
            assert!(matches!(
                outcome,
                RuntimeOutcome::Exploration(ModelCheckOutcome::Violated { .. })
            ));
            let history = history.expect("the selected finding retains its issuing history");
            let witness = history
                .selected_end()
                .expect("the selected endpoint belongs to this history")
                .reconstruct()
                .expect("the issuing history reconstructs its selected witness");
            assert!(witness.prefix.iter().all(|step| {
                step.transition.receiver() == Some(receiver_text)
                    && step.transition.arguments().is_empty()
            }));
            witness
        })
    })
}

fn assert_witness(witness: &fsl_replay::TemporalCounterexample, root: usize, states: &[&str]) {
    assert_eq!(witness.initial_state, root);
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

#[trace("FR-951-AC-2", "FR-127-AC-22")]
#[test]
fn explorer_handoff_reports_ordinary_closure() {
    check_ordered(&[("root", 0)], 3, |bound, _| {
        bound.with_parts(|_subject, claim, _system, outcome, history| {
            assert!(claim.is_some());
            assert!(history.is_none());
            let stats = match outcome {
                RuntimeOutcome::Exhaustive { stats }
                | RuntimeOutcome::Exploration(ModelCheckOutcome::HoldsUnchecked { stats }) => stats,
                other => panic!("expected ordinary exact closure: {other:?}"),
            };
            assert_eq!(stats.product_states, 4);
        });
    });
}
