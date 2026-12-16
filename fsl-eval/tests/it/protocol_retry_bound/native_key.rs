// SPDX-License-Identifier: AGPL-3.0-or-later
//! Funded native key owners over the original compensation fixture.

use super::*;
use filament_exact::{
    Cancel, CancelCause, Integer, IntegerDecimalBudget, Reservation, ReservationDenied,
};
use filament_semantic_value::memory::MemoryModelName;
use fsl_eval::simulation::model::{ModelKeyBudget, ModelKeyError};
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
    let state = selected.try_initial().unwrap().remove(0);
    let transition = selected.successors(&state).unwrap().successors.remove(0).0;
    let key = SubjectSystem::canonical_state_key(&selected, &state).unwrap();
    assert_eq!(
        key.as_bytes(),
        selected
            .encoded_state_key(&state, identity)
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
        SubjectSystem::canonical_state_key(&restricted, &state).map(|key| key.as_bytes().to_vec()),
        SubjectSystem::transition_key(&restricted, &transition),
    ] {
        match error {
            Err(EncodingRefusal::Limit(limit)) => {
                assert_eq!(limit.setting(), Setting::IdentityInputBytes);
                assert_eq!(limit.configured_bound(), 0);
                assert!(limit.actual() > 0);
            }
            other => panic!("the original owner bound refuses without a fresh grant: {other:?}"),
        }
    }
}

// The caller's actual ModelKeyBudget seam. ReferenceBudget identity and native
// join ownership are exercised through the original-subject prefix factory.
struct KeyBudget {
    work: u64,
    storage: usize,
    work_limit: u64,
    storage_limit: usize,
    first_unpaid: Option<&'static str>,
}
impl KeyBudget {
    fn funded() -> Self {
        Self {
            work: 0,
            storage: 0,
            work_limit: 100_000_000,
            storage_limit: 1_000_000_000,
            first_unpaid: None,
        }
    }
}
impl Reservation for KeyBudget {
    fn reserve(&mut self, bytes: usize) -> Result<(), ReservationDenied> {
        if self.first_unpaid.is_some() {
            return Err(ReservationDenied);
        }
        match self.storage.checked_add(bytes) {
            Some(next) if next <= self.storage_limit => {
                self.storage = next;
                Ok(())
            }
            _ => {
                self.first_unpaid = Some("storage");
                Err(ReservationDenied)
            }
        }
    }
}
impl IntegerDecimalBudget for KeyBudget {
    fn work(&mut self, units: u64) -> Result<(), ReservationDenied> {
        if self.first_unpaid.is_some() {
            return Err(ReservationDenied);
        }
        match self.work.checked_add(units) {
            Some(next) if next <= self.work_limit => {
                self.work = next;
                Ok(())
            }
            _ => {
                self.first_unpaid = Some("work");
                Err(ReservationDenied)
            }
        }
    }
}
impl ModelKeyBudget for KeyBudget {
    fn integer(&mut self, _: &Integer) -> Result<(), ReservationDenied> {
        self.work(1)
    }
}

#[test]
#[trace("FR-205-AC-9", "FR-120-AC-42")]
fn native_key_projection_keeps_original_registration_rest_and_memory_fields() {
    let fixture = fixture_for_template_with_event(1, None, "Refund", true);
    let system = system(&fixture);
    let cancel = Cancel::new();
    system.model().cancel_plan_with(&cancel);
    let identity = system.identity_limits();
    let mut budget = KeyBudget::funded();
    assert_eq!(system.memory().models(), &[MemoryModelName::Sc]);
    let initial = system
        .try_initial()
        .expect("the actual origin states settle")
        .remove(0);
    let (_, registered) = bounded_step_successors(&system, StepKind::Event)
        .expect("the actual forward effect is reachable");
    let (_, completed) =
        recovery_cend_successors(&system).expect("the actual compensation reaches cend");
    let states = std::iter::once(initial)
        .chain(registered.into_iter().map(|(_, state)| state))
        .chain(completed.into_iter().map(|(_, state)| state));
    let mut seen_registration = false;
    let mut seen_attempt = false;
    for state in states {
        let actual = system
            .concrete_key_with_budget(&state, identity, &mut budget, &cancel)
            .expect("the existing exact key is admitted by the original caller budget");
        let legacy = system
            .encoded_state_key(&state, identity)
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
    assert!(budget.work > 0 && budget.storage > 0);
}

#[test]
#[trace("FR-120-AC-42")]
fn native_key_projection_keeps_spent_allowances_and_typed_cancellation() {
    let fixture = fixture(1);
    for resource in ["work", "storage"] {
        let system = system(&fixture);
        let cancel = Cancel::new();
        system.model().cancel_plan_with(&cancel);
        let state = system
            .try_initial()
            .expect("original initial states")
            .remove(0);
        let mut budget = KeyBudget::funded();
        if resource == "work" {
            budget
                .work(budget.work_limit)
                .expect("earlier actual caller work spends the original allowance");
        } else {
            budget
                .reserve(budget.storage_limit)
                .expect("earlier actual caller storage spends the original allowance");
        }
        assert_eq!(
            system.concrete_key_with_budget(&state, system.identity_limits(), &mut budget, &cancel),
            Err(ModelKeyError::Denied)
        );
        assert_eq!(budget.first_unpaid, Some(resource));
        if resource == "work" {
            assert_eq!(budget.work, budget.work_limit);
        } else {
            assert_eq!(budget.storage, budget.storage_limit);
        }
    }
    for cause in [CancelCause::Requested, CancelCause::Deadline] {
        let system = system(&fixture);
        let cancel = Cancel::new();
        system.model().cancel_plan_with(&cancel);
        let state = system
            .try_initial()
            .expect("original initial states")
            .remove(0);
        let mut budget = KeyBudget::funded();
        budget.work(7).expect("earlier original work");
        budget.reserve(11).expect("earlier original storage");
        let consumed = (budget.work, budget.storage);
        cancel.cancel(cause);
        assert_eq!(
            system.concrete_key_with_budget(&state, system.identity_limits(), &mut budget, &cancel),
            Err(ModelKeyError::Cancelled(cause))
        );
        assert_eq!((budget.work, budget.storage), consumed);
    }
}
