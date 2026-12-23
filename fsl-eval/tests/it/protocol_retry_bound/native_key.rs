// SPDX-License-Identifier: AGPL-3.0-or-later
//! Funded native key owners over the original compensation fixture.

use super::*;
use crate::support::route;
use filament_exact::{CancelCause, Stop};
use filament_semantic_value::memory::MemoryModelName;
use fsl_eval::simulation::model::ModelKeyError;
use fsl_eval::simulation::protocol::{MemoryModel, RestKind, Status};
use fsl_eval::simulation::TransitionSystem;
use serde_json::Value as Json;

#[test]
#[trace("FR-1051-AC-43", "FR-259-AC-6", "FR-259-AC-7")]
fn canonical_protocol_keys_use_the_selected_owner_identity_allowance() {
    use filament_semantic_value::identity_limits::IdentityLimits;
    use fsl_eval::simulation::SubjectSystem;
    use fsl_foundation::diagnostic::EncodingRefusal;
    use fsl_foundation::Setting;

    let fixture = fixture(1);
    let identity = IdentityLimits {
        input_bytes: 1_000_003,
    };
    let selected = system(&fixture).with_identity_limits(identity);
    let state = selected
        .try_initial(&mut route::root(&route::bounds()))
        .unwrap()
        .remove(0);
    let transition = selected
        .successors(&state, &mut route::root(&route::bounds()))
        .unwrap()
        .successors
        .remove(0)
        .0;
    let key = SubjectSystem::canonical_state_key(&selected, &state, &route::root(&route::bounds()))
        .unwrap();
    assert_eq!(
        key.as_bytes(),
        selected
            .encoded_state_key(&state, identity, &route::root(&route::bounds()))
            .unwrap()
            .as_bytes()
    );
    assert_eq!(
        SubjectSystem::transition_key(&selected, &transition).unwrap(),
        selected
            .encoded_transition_key(&transition, identity)
            .unwrap()
    );

    let restricted = selected.with_identity_limits(IdentityLimits { input_bytes: 0 });
    for error in [
        SubjectSystem::canonical_state_key(&restricted, &state, &route::root(&route::bounds()))
            .map(|key| key.as_bytes().to_vec()),
        SubjectSystem::transition_key(&restricted, &transition)
            .map_err(fsl_eval::simulation::StateKeyError::Encoding),
    ] {
        match error {
            Err(fsl_eval::simulation::StateKeyError::Encoding(EncodingRefusal::Limit(limit))) => {
                assert_eq!(limit.setting(), Setting::IdentityInputBytes);
                assert_eq!(limit.configured_bound(), 0);
                assert!(limit.actual() > 0);
            }
            other => panic!("the original owner bound refuses without a fresh grant: {other:?}"),
        }
    }
}

#[test]
#[trace("FR-205-AC-9", "FR-120-AC-42")]
fn native_key_projection_keeps_original_registration_rest_and_memory_fields() {
    let fixture = fixture_for_template_with_event(1, None, "Refund", true);
    let system = system(&fixture);
    let bounds = route::bounds();
    let ctx = route::root(&bounds);
    let identity = system.identity_limits();
    assert_eq!(system.memory().models(), &[MemoryModelName::Sc]);
    let initial = system
        .try_initial(&mut route::root(&route::bounds()))
        .expect("the actual origin states settle")
        .remove(0);
    let (_, registered) = bounded_step_successors(&system, StepKind::Event)
        .expect("the actual forward effect walk completes")
        .expect("the actual forward effect is reachable");
    let (_, completed) =
        recovery_cend_successors(&system)
            .expect("the actual compensation walk completes")
            .expect("the actual compensation reaches cend");
    let states = std::iter::once(initial)
        .chain(registered.into_iter().map(|(_, state)| state))
        .chain(completed.into_iter().map(|(_, state)| state));
    let mut seen_registration = false;
    let mut seen_attempt = false;
    for state in states {
        let actual = system
            .concrete_key_with_budget(&state, identity, &ctx)
            .expect("the existing exact key is admitted by the original caller budget");
        let legacy = system
            .encoded_state_key(&state, identity, &route::root(&route::bounds()))
            .expect("the legacy native key encodes");
        assert_eq!(actual.as_bytes(), legacy.as_bytes());
        let key: Json = serde_json::from_slice(actual.as_bytes()).expect("canonical native key");
        assert_eq!(
            key["memory"],
            serde_json::json!({"type":"map","entries":[]})
        );
        let control = key["control"]["entries"]
            .as_array()
            .expect("native controls");
        let registrations: Vec<_> = control
            .iter()
            .filter(|entry| entry["key"]["type"] == "registration")
            .collect();
        let native: Vec<_> = system
            .recording_registrations(&state, 0)
            .into_iter()
            .flatten()
            .map(|registration| registration.expect("the original template resolves"))
            .collect();
        assert_eq!(registrations.len(), native.len());
        for registration in native {
            seen_registration = true;
            let row = registrations
                .iter()
                .find(|entry| {
                    entry["key"]["template"] == registration.template()
                        && entry["key"]["ordinal"].as_str()
                            == Some(registration.ordinal().to_string().as_str())
                })
                .expect("each native registration has its full key and state");
            let status = match registration.status() {
                Status::Registered => "registered",
                Status::Activated => "activated",
                Status::Closed => "closed",
                Status::Recovered => "recovered",
                Status::Unrecovered => "unrecovered",
                Status::TimedOut => "timed-out",
            };
            assert_eq!(row["value"]["status"], status);
            let attempts = row["value"]["attempts"]
                .as_array()
                .expect("native attempts");
            assert_eq!(attempts.len(), registration.attempts().count());
            seen_attempt |= !attempts.is_empty();
        }
        for thread in system.threads(&state).expect("original live threads") {
            let path = filament_canonical::to_vec(
                &thread.path,
                filament_canonical::Limits::new(identity.input_bytes),
            )
            .expect("the original thread path encodes");
            let path: Json = serde_json::from_slice(&path).expect("thread path JSON");
            let row = control
                .iter()
                .find(|entry| entry["key"] == path)
                .expect("each native thread has a control row");
            let kind = match thread.rest_point.kind {
                RestKind::Node => "node",
                RestKind::Fork => "fork",
                RestKind::Join => "join",
                RestKind::RetryPoint => "retry-point",
                RestKind::End => "end",
            };
            assert_eq!(row["value"]["rest"]["kind"], kind);
            assert_eq!(
                row["value"]["rest"]["node"],
                serde_json::json!(thread.rest_point.node)
            );
        }
    }
    assert!(
        seen_registration,
        "the real fixture exercised registration keys"
    );
    assert!(
        seen_attempt,
        "the real fixture exercised retained attempt records"
    );
}

#[test]
#[trace("FR-120-AC-42")]
fn native_key_projection_keeps_spent_allowances_and_typed_cancellation() {
    let fixture = fixture(1);
    let system = system(&fixture);
    let state = system
        .try_initial(&mut route::root(&route::bounds()))
        .expect("original initial states")
        .remove(0);
    let bounds = route::bounds();
    let short = route::root_with_storage(&bounds, 0);
    assert!(matches!(
        system.concrete_key_with_budget(&state, system.identity_limits(), &short),
        Err(ModelKeyError::Stopped(record))
            if record.cause == fsl_foundation::stop_record::StopCause::StorageLimit
    ));
    for cause in [CancelCause::Requested, CancelCause::Deadline] {
        let cancelled = route::cancelled(cause);
        let ctx = route::root(&cancelled);
        assert!(matches!(
            system.concrete_key_with_budget(&state, system.identity_limits(), &ctx),
            Err(ModelKeyError::Stopped(record))
                if record.cause == match cause {
                    CancelCause::Requested => fsl_foundation::stop_record::StopCause::Cancelled,
                    CancelCause::Deadline => fsl_foundation::stop_record::StopCause::Deadline,
                }
        ));
    }
}
