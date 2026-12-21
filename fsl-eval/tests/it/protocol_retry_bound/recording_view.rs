// SPDX-License-Identifier: AGPL-3.0-or-later
//! Recording views over the existing bounded source compensation fixture.

use crate::support::route;
use filament_canonical::{Encode, Limits};
use filament_exact::Value;
use fsl_eval::simulation::protocol::{ProtocolThreadDisposition, Status};
use fsl_eval::simulation::TransitionSystem;

use super::*;

fn encoded(value: &impl Encode) -> serde_json::Value {
    let bytes = filament_canonical::to_vec(value, Limits::new(1_048_576))
        .expect("the bounded native record encodes");
    serde_json::from_slice(&bytes).expect("the native encoding is JSON")
}

#[test]
#[trace("FSpec-FR-736-AC-3", "FSpec-FR-737-AC-8")]
fn recording_view_distinguishes_absent_instances_from_known_empty_ones() {
    let fixture = fixture(1);
    let system = system(&fixture);
    let initial = system
        .try_initial(&mut route::root(&route::bounds()))
        .expect("the source fixture has initial states")
        .into_iter()
        .next()
        .expect("an origin workflow starts");
    let threads = system.threads(&initial).expect("native threads resolve");
    let instance = threads
        .first()
        .expect("the origin thread runs")
        .path
        .instance;

    assert_eq!(
        system
            .recording_registrations(&initial, instance)
            .expect("the native instance is known")
            .count(),
        0
    );
    assert_eq!(
        system.recording_recovery_summary(&initial, instance),
        Some("untriggered"),
        "absence of a completion does not establish Activated/Pending"
    );
    assert!(system.recording_registrations(&initial, u64::MAX).is_none());
    assert_eq!(system.recording_recovery_summary(&initial, u64::MAX), None);
}

#[test]
#[trace("FSpec-FR-737-AC-7", "FSpec-FR-737-AC-8")]
fn recording_view_borrows_real_folded_registration_activation_and_captures() {
    let fixture = fixture_for_template_with_event(1, None, "Refund", true);
    let system = system(&fixture);
    let (_, effects) = bounded_step_successors(&system, StepKind::Event)
        .expect("the source fixture forward-effect walk completes")
        .expect("the source fixture reaches its forward effect");
    let (effect, registered) = effects.first().expect("the effect has a native successor");
    let occurrence = effect
        .business_effect()
        .expect("the native effect has its occurrence");
    let registrations: Vec<_> = system
        .recording_registrations(registered, occurrence.instance())
        .expect("the native effect's instance exists")
        .collect::<Result<_, _>>()
        .expect("the original template resolves");
    assert_eq!(registrations.len(), 1);
    let registration = &registrations[0];
    assert_eq!(registration.template(), "Refunds::Refund");
    assert_eq!(registration.thread(), occurrence.path());
    assert_eq!(registration.status(), Status::Registered);
    assert_eq!(registration.captures().count(), 0);
    assert_eq!(registration.live_compensation_threads().count(), 0);
    assert_eq!(
        system.recording_recovery_summary(registered, occurrence.instance()),
        Some("untriggered")
    );

    let triggers = system
        .successors(registered, &mut route::root(&route::bounds()))
        .expect("the native registered state expands");
    let (trigger, activated) = triggers
        .successors
        .iter()
        .find(|(transition, state)| {
            let instance = transition
                .thread()
                .expect("the event owns a native thread")
                .instance;
            system
                .recording_registrations(state, instance)
                .expect("the event's native instance exists")
                .any(|view| {
                    view.expect("the original template resolves").status() == Status::Activated
                })
        })
        .expect("a true trigger genuinely activates the registration");
    assert!(matches!(
        trigger.binder_record(),
        Some(Value::Boolean(true))
    ));
    let instance = trigger
        .thread()
        .expect("the trigger has a native thread")
        .instance;
    let registration = system
        .recording_registrations(activated, instance)
        .expect("the activated instance exists")
        .next()
        .expect("the activated registration remains")
        .expect("its original template resolves");
    let captures: Vec<_> = registration.captures().collect();
    assert_eq!(captures.len(), 1);
    assert_eq!(captures[0].name(), "activated");
    assert!(matches!(captures[0].value(), Some(Value::Boolean(true))));
    assert_eq!(encoded(captures[0].encoding())["value"], true);
    let threads: Vec<_> = registration.live_compensation_threads().collect();
    assert_eq!(threads.len(), 1);
    assert_eq!(threads[0].path().instance, instance);
    assert_eq!(threads[0].disposition(), ProtocolThreadDisposition::Running);
    assert_eq!(threads[0].attempt_count(), 0);
    assert!(threads[0].attempt_record().is_none());
    assert_eq!(
        system.recording_recovery_summary(activated, instance),
        Some("pending")
    );
}

#[test]
#[trace("FR-893-AC-1", "FSpec-FR-737-AC-8")]
fn recording_view_retains_original_attempt_record_outcome_and_live_thread() {
    let fixture = fixture_for_template_with_event(1, None, "Refund", true);
    let system = system(&fixture);
    let (_, attempts) = bounded_step_successors(&system, StepKind::CFail)
        .expect("the native fixture failed-attempt walk completes")
        .expect("the native fixture reaches a failed compensation attempt");
    let (attempt, state) = attempts
        .first()
        .expect("the failed attempt has a successor");
    let key = attempt
        .registration()
        .expect("the native attempt names its registration");
    let instance = key.thread.instance;
    let registration = system
        .recording_registrations(state, instance)
        .expect("the attempted instance exists")
        .find(|view| {
            let view = view.as_ref().expect("the original template resolves");
            view.template() == key.template
                && view.thread() == &key.thread
                && view.ordinal() == key.ordinal
        })
        .expect("the exact native registration remains")
        .expect("the template lookup succeeds");
    assert_eq!(registration.status(), Status::Activated);
    let facts: Vec<_> = registration.attempts().collect();
    assert_eq!(facts.len(), 1);
    assert_eq!(facts[0].outcome(), "failed");
    assert_eq!(facts[0].retry_of(), None);
    let transition = fsl_eval::simulation::protocol::transition_json(attempt)
        .expect("the original attempt identity encodes");
    assert_eq!(encoded(facts[0].record()), transition["record"]);
    let threads: Vec<_> = registration.live_compensation_threads().collect();
    assert_eq!(threads.len(), 1);
    assert_eq!(Some(threads[0].path()), attempt.thread());
    assert_eq!(threads[0].attempt_count(), 1);
    assert!(
        threads[0].attempt_record().is_none(),
        "the constant retry predicate retains no record"
    );
    assert!(threads[0].attempt_value().is_none());
    assert_eq!(
        system.recording_recovery_summary(state, instance),
        Some("pending")
    );
}

#[test]
#[trace("FR-893-AC-2", "FSpec-FR-737-AC-8", "FSpec-FR-736-AC-3")]
fn recording_view_uses_boolean_cend_status_and_keeps_attempt_labels_separate() {
    let fixture = fixture_with_recovery_view(1, true);
    let system = system(&fixture);
    let (prefix, completions) = recovery_cend_successors(&system)
        .expect("the genuine bounded source-prefix walk completes")
        .expect("the genuine bounded source prefix reaches cend");
    let expected_attempt = prefix
        .iter()
        .rev()
        .find_map(|step| match step["step"].as_str() {
            Some("cattempt") => Some("successful"),
            Some("cfail") => Some("failed"),
            Some("ctimeout") => Some("timed-out"),
            _ => None,
        })
        .expect("the original prefix contains an actual attempt");
    let mut saw_recovered = false;
    let mut saw_unrecovered = false;
    for (completion, state) in completions {
        let key = completion
            .registration()
            .expect("cend names its original registration");
        let record = system
            .binder_record_json(&completion)
            .expect("the cend record encodes")
            .expect("the recovery predicate reads its record");
        let balance =
            scalar_text(named_member(&record, "bal").expect("the authored record has bal"))
                .expect("the balance is a bounded integer");
        let registration = system
            .recording_registrations(&state, key.thread.instance)
            .expect("the completed instance remains")
            .find(|view| {
                let view = view.as_ref().expect("the original template resolves");
                view.template() == key.template
                    && view.thread() == &key.thread
                    && view.ordinal() == key.ordinal
            })
            .expect("the exact completed registration remains")
            .expect("its original template resolves");
        let expected_status = match balance {
            "0" => {
                saw_recovered = true;
                Status::Recovered
            }
            "1" => {
                saw_unrecovered = true;
                Status::Unrecovered
            }
            _ => panic!("the independent finite recovery input is 0 or 1"),
        };
        assert_eq!(registration.status(), expected_status);
        assert_eq!(registration.live_compensation_threads().count(), 0);
        let facts: Vec<_> = registration.attempts().collect();
        assert_eq!(facts.len(), 1);
        assert_eq!(
            facts[0].outcome(),
            expected_attempt,
            "cend cannot rewrite its earlier attempt"
        );
        assert_eq!(
            system.recording_recovery_summary(&state, key.thread.instance),
            Some(if balance == "0" {
                "recovered"
            } else {
                "unrecovered"
            })
        );
    }
    assert!(
        saw_recovered && saw_unrecovered,
        "both independently authored recovery records execute"
    );
}
