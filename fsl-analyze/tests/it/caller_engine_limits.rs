//! FR-255 "Lifecycle caller-limit coverage": the engine settings `analyze`
//! accepts reach the items that read them.

use std::cell::RefCell;
use std::path::Path;

use fsl_analyze::analyze::document::Negotiate;
use fsl_analyze::analyze::{ClaimItem, Diagnostic, ItemForm};
use fsl_foundation::{Setting, SettingLimits};
use fsl_route::routing::Disposition;
use ix_trace_rs::trace;
use serde_json::json;

use crate::analyze_cli_support::{
    analyze_under, bounded, counter_request, label, Fr290, Workspace,
};

/// [`Fr290`] that keeps the form of each item it negotiates.
#[derive(Default)]
struct Recording(RefCell<Vec<Option<ItemForm>>>);

impl Negotiate for Recording {
    fn negotiate(
        &self,
        item: &ClaimItem,
        candidates: &fsl_route::CandidateOutcome,
    ) -> (Disposition, Option<Diagnostic>) {
        self.0.borrow_mut().push(item.form.clone());
        Fr290.negotiate(item, candidates)
    }
}

/// The forms the items of `request` are negotiated with under `settings`.
fn negotiated_forms(request: &Path, settings: &[(Setting, u64)]) -> Vec<Option<ItemForm>> {
    let mut caller = fsl_command::command::CommandLimits::analyze();
    for (setting, bound) in settings {
        assert!(caller.set_bound(*setting, *bound), "{setting}");
    }
    let recording = Recording::default();
    fsl_command::command::analyze_with_limits(
        request,
        fsl_command::command::RunLimits::default(),
        &caller,
        &recording,
        &filament_exact::Cancel::new(),
    )
    .expect("the request is accepted");
    recording.0.into_inner()
}

/// FR-255-AC-49 (TC-721): each of the ten `model_check.*` bounds the caller
/// sets is the bound the temporal item runs under.
#[trace("TC-721", "FR-255-AC-49")]
#[test]
fn caller_model_check_bounds_reach_the_temporal_item() {
    let ws = Workspace::new("caller-model-check-bounds");
    let request = counter_request(&ws, &bounded(), json!([{"claim": "Bounded"}]));
    let forms = negotiated_forms(
        &request,
        &[
            (Setting::ModelCheckMaxStates, 101),
            (Setting::ModelCheckMaxTransitions, 102),
            (Setting::ModelCheckMaxAutomatonStates, 103),
            (Setting::ModelCheckWitnessSamples, 104),
            (Setting::ModelCheckMaxWalkSteps, 105),
            (Setting::ModelCheckMaxWitnessSet, 106),
            (Setting::ModelCheckMaxRelationTuples, 107),
            (Setting::ModelCheckMaxLiveInstances, 108),
            (Setting::ModelCheckMaxStoreBuffer, 109),
            (Setting::ModelCheckMaxMessages, 110),
        ],
    );
    let [Some(ItemForm::Temporal(form))] = forms.as_slice() else {
        panic!("one temporal item");
    };
    assert_eq!(form.limits.limits.max_states, 101);
    assert_eq!(form.limits.limits.max_transitions, 102);
    assert_eq!(form.limits.max_automaton_states, 103);
    assert_eq!(form.limits.witness_samples, 104);
    assert_eq!(form.witness_samples, Some(104));
    assert_eq!(form.limits.max_walk_steps, 105);
    assert_eq!(form.limits.max_witness_set, 106);
    assert_eq!(form.limits.max_relation_tuples, 107);
    assert_eq!(form.max_live_instances, Some(108));
    assert_eq!(form.max_store_buffer, Some(109));
    assert_eq!(form.max_messages, Some(110));
}

/// FR-255-AC-49 (TC-721): a caller's `model_check.max_states` stops the item,
/// which names that limit.
#[trace("TC-721", "FR-255-AC-49")]
#[test]
fn a_caller_model_check_state_bound_stops_the_item() {
    let ws = Workspace::new("caller-model-check-stop");
    let request = counter_request(&ws, &bounded(), json!([{"claim": "Bounded"}]));
    let run = analyze_under(&request, &[(Setting::ModelCheckMaxStates, 1)]);
    let item = run.item(0);
    assert_eq!(label(&item), "incomplete", "{item}");
    let record = item["record"].to_string();
    assert!(record.contains("max_states"), "{record}");
    assert_eq!(run.exit, 22, "{}", run.document());
}

/// FR-255-AC-49 (TC-721): a bound the item and the caller both state refuses
/// the request, naming the item and the setting.
#[trace("TC-721", "FR-255-AC-49")]
#[test]
fn a_model_check_bound_stated_twice_is_refused() {
    for (temporal, setting) in [
        (
            json!({"limits": {"max_states": 100}}),
            Setting::ModelCheckMaxStates,
        ),
        (
            json!({"limits": {"max_transitions": 100}}),
            Setting::ModelCheckMaxTransitions,
        ),
        (
            json!({"limits": {"max_walk_steps": 100}}),
            Setting::ModelCheckMaxWalkSteps,
        ),
        (
            json!({"limits": {"max_store_buffer": 2}}),
            Setting::ModelCheckMaxStoreBuffer,
        ),
    ] {
        let ws = Workspace::new("caller-model-check-twice");
        let request = counter_request(
            &ws,
            &bounded(),
            json!([{"claim": "Bounded", "temporal": temporal}]),
        );
        let run = analyze_under(&request, &[(setting, 5)]);
        assert_eq!(run.exit, 20, "{}", run.document());
        let document = run.document().to_string();
        assert!(document.contains("items[0]"), "{document}");
        assert!(document.contains(&setting.to_string()), "{document}");
    }
}

/// FR-255-AC-49 (TC-721): a hybrid item silent on `hybrid.limits` carries the
/// caller's bounds, and one stating a bound the caller set is refused.
#[trace("TC-721", "FR-255-AC-49")]
#[test]
fn caller_hybrid_bounds_reach_the_hybrid_item() {
    let unit = crate::hybrid_requests::braking(&crate::hybrid_requests::claim(
        "Bounded",
        "always holds(h.v < 30)",
    ));
    let settings = [
        (Setting::HybridMaxSolverSteps, 9),
        (Setting::HybridMaxSolverTime, 7),
    ];
    let ws = Workspace::new("caller-hybrid-bounds");
    let request = crate::hybrid_requests::request(
        &ws,
        &unit,
        json!([{"claim": "Bounded", "backend": "hybrid-fixture"}]),
        json!({}),
    );
    let forms = negotiated_forms(&request, &settings);
    let [Some(ItemForm::Hybrid(form))] = forms.as_slice() else {
        panic!("one hybrid item");
    };
    let seven = filament_exact::Rational::from_integer(filament_exact::Integer::from(7_u64));
    assert_eq!(
        form.limits,
        fsl_replay::SolverBudget::from_request(Some(&seven), Some(9)).expect("a budget")
    );

    let ws = Workspace::new("caller-hybrid-twice");
    let request = crate::hybrid_requests::request(
        &ws,
        &unit,
        json!([{"claim": "Bounded", "backend": "hybrid-fixture",
            "hybrid": {"limits": {"max_solver_steps": 3}}}]),
        json!({}),
    );
    let run = analyze_under(&request, &settings);
    assert_eq!(run.exit, 20, "{}", run.document());
    let document = run.document().to_string();
    assert!(document.contains("items[0]"), "{document}");
    assert!(document.contains("hybrid.max_solver_steps"), "{document}");
}
