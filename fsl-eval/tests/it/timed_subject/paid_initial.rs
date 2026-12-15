// SPDX-License-Identifier: AGPL-3.0-or-later
//! Original caller admission for the ordinary timed initial constructor.

use super::*;
use filament_exact::{Cancel, CancelCause, ReservationDenied, Value};
use filament_semantic_value::identity_limits::IdentityLimits;
use fsl_eval::simulation::model::{ModelKeyBudget, ModelKeyError, ModelKeyExpansionError};

pub(super) struct Budget {
    pub(super) requests: usize,
    pub(super) deny_request: Option<usize>,
    storage: usize,
    work: u64,
    pub(super) storage_bound: usize,
    work_bound: u64,
    integer_bound: u64,
    pub(super) cancel_integer: Option<Cancel>,
}
impl Budget {
    pub(super) fn admitting() -> Self {
        Self {
            requests: 0,
            deny_request: None,
            storage: 0,
            work: 0,
            storage_bound: usize::MAX,
            work_bound: u64::MAX,
            integer_bound: u64::MAX,
            cancel_integer: None,
        }
    }
}
impl filament_exact::Reservation for Budget {
    fn reserve(&mut self, bytes: usize) -> Result<(), ReservationDenied> {
        self.requests += 1;
        if self.deny_request == Some(self.requests) {
            return Err(ReservationDenied);
        }
        let next = self
            .storage
            .checked_add(bytes)
            .filter(|next| *next <= self.storage_bound)
            .ok_or(ReservationDenied)?;
        self.storage = next;
        Ok(())
    }
}
impl filament_exact::IntegerDecimalBudget for Budget {
    fn work(&mut self, units: u64) -> Result<(), ReservationDenied> {
        let next = self
            .work
            .checked_add(units)
            .filter(|next| *next <= self.work_bound)
            .ok_or(ReservationDenied)?;
        self.work = next;
        Ok(())
    }
}
impl ModelKeyBudget for Budget {
    fn integer(&mut self, value: &Integer) -> Result<(), ReservationDenied> {
        if let Some(cancel) = &self.cancel_integer {
            cancel.cancel(CancelCause::Deadline);
        }
        (value.magnitude_bits() <= self.integer_bound)
            .then_some(())
            .ok_or(ReservationDenied)
    }
}

#[trace("FR-204-AC-45", "FR-230-AC-48")]
#[test]
fn paid_timed_initial_preserves_count_distribution_order_and_bound_sentinel() {
    let fields = ["u", "v"]
        .into_iter()
        .map(|name| {
            (
                name,
                "ix://filament/native/Clock".to_owned(),
                Some(json!({"lower": 0, "ordered": true, "unique": false})),
            )
        })
        .collect();
    let world = world_holding(
        cells_document(vec![], fields, &[], &[]),
        "",
        &only(&["work"], ""),
        json!({"t": {"record": {"type": ident("Timer"), "fields": {"n": {"integer": "0"}}}}}),
    );
    let held = system(&world);
    let timed = TimedSystem::with_max_clocks(&held, "M", std::num::NonZeroU64::new(5).unwrap())
        .expect("the two unbounded clock counts share the original bound");
    let legacy = timed
        .initial()
        .expect("the fixture initial domain constructs");
    let mut paid = Budget::admitting();
    let admitted = timed
        .initial_with_budget(IdentityLimits::default(), &mut paid, &Cancel::new())
        .expect("the original constructor is paid");
    let keys = |states: &[TimedState]| {
        states
            .iter()
            .map(|state| timed.state_key(state).unwrap())
            .collect::<Vec<_>>()
    };
    assert_eq!(
        keys(&admitted),
        keys(&legacy),
        "stable original distribution order and sentinel"
    );
    assert!(admitted.len() > 3, "both count holders actually expand");
    assert!(timed.live_clocks(admitted.last().unwrap().discrete()) > 5);
    assert!(paid.storage > 0 && paid.work > 0);

    let mut denied = Budget {
        storage_bound: 0,
        ..Budget::admitting()
    };
    assert!(matches!(
        timed.initial_with_budget(IdentityLimits::default(), &mut denied, &Cancel::new()),
        Err(ModelKeyExpansionError::Key(ModelKeyError::Denied))
    ));
    assert_eq!(denied.storage, 0);
    let mut denied = Budget {
        work_bound: 0,
        ..Budget::admitting()
    };
    assert!(matches!(
        timed.initial_with_budget(IdentityLimits::default(), &mut denied, &Cancel::new()),
        Err(ModelKeyExpansionError::Key(ModelKeyError::Denied))
    ));
    assert_eq!((denied.storage, denied.work), (0, 0));
    let mut denied = Budget {
        integer_bound: 0,
        ..Budget::admitting()
    };
    assert!(matches!(
        timed.initial_with_budget(IdentityLimits::default(), &mut denied, &Cancel::new()),
        Err(ModelKeyExpansionError::Key(ModelKeyError::Denied))
    ));
    assert_eq!(
        denied.storage, 0,
        "integer refusal precedes the zero valuation allocation"
    );
    let cancel = Cancel::new();
    let mut denied = Budget {
        cancel_integer: Some(cancel.clone()),
        ..Budget::admitting()
    };
    assert!(matches!(
        timed.initial_with_budget(IdentityLimits::default(), &mut denied, &cancel),
        Err(ModelKeyExpansionError::Key(ModelKeyError::Cancelled(
            CancelCause::Deadline
        )))
    ));
    assert_eq!(denied.storage, 0);
}

#[trace("FR-204-AC-45", "FR-230-AC-48")]
#[test]
fn paid_timed_initial_and_state_copy_preserve_optional_presence_and_provenance() {
    let world = world_over(option_clock_document(), "", &only(&["work"], ""));
    let held = system(&world);
    let timed = TimedSystem::new(&held, "M").unwrap();
    let legacy = timed
        .initial()
        .expect("the fixture initial domain constructs");
    let initial = timed
        .initial_with_budget(
            IdentityLimits::default(),
            &mut Budget::admitting(),
            &Cancel::new(),
        )
        .unwrap();
    assert_eq!(initial.len(), 2, "both original optional-clock presences");
    for (state, expected) in initial.into_iter().zip(&legacy) {
        assert_eq!(
            timed.state_key(&state).unwrap(),
            timed.state_key(expected).unwrap()
        );
        let (model, clocks) = state.into_parts();
        let mut paid = Budget::admitting();
        let copy = held
            .clone_state_with_budget(&model, IdentityLimits::default(), &mut paid, &Cancel::new())
            .unwrap();
        assert_eq!(copy.anchor(), model.anchor());
        assert_eq!(copy.reached_by(), model.reached_by());
        assert_eq!(
            timed.state_key(&TimedState::new(copy, clocks)).unwrap(),
            timed.state_key(expected).unwrap()
        );
        let mut denied = Budget {
            storage_bound: 0,
            ..Budget::admitting()
        };
        assert!(matches!(
            held.clone_state_with_budget(
                &model,
                IdentityLimits::default(),
                &mut denied,
                &Cancel::new()
            ),
            Err(ModelKeyError::Denied)
        ));
    }
}

#[trace("FR-204-AC-45")]
#[test]
fn paid_model_value_copy_charges_owned_payloads_and_shares_existing_value_arcs() {
    let world = world(&rpc_unit(4, ""));
    let held = system(&world);
    // The official Exact marker remains unavailable after transport; copying
    // this inline tag neither observes it nor turns it into a scalar value.
    let mut marker_budget = Budget {
        storage_bound: 0,
        ..Budget::admitting()
    };
    let marker = held
        .clone_value_with_budget(
            &Value::UnavailableSequenceOccurrence,
            IdentityLimits::default(),
            &mut marker_budget,
            &Cancel::new(),
        )
        .unwrap();
    assert!(matches!(marker, Value::UnavailableSequenceOccurrence));
    assert_eq!(marker_budget.storage, 0);
    let text = Value::String("owned value".to_owned());
    let mut paid = Budget::admitting();
    let copy = held
        .clone_value_with_budget(&text, IdentityLimits::default(), &mut paid, &Cancel::new())
        .unwrap();
    assert!(matches!(copy, Value::String(value) if value == "owned value"));
    assert_eq!(paid.storage, "owned value".len());
    let mut denied = Budget {
        storage_bound: "owned value".len() - 1,
        ..Budget::admitting()
    };
    assert!(matches!(
        held.clone_value_with_budget(
            &text,
            IdentityLimits::default(),
            &mut denied,
            &Cancel::new()
        ),
        Err(ModelKeyError::Denied)
    ));
    let large: Integer = "34028236692093846346337460743176821145600000000000000000000000000000"
        .parse()
        .unwrap();
    let footprint = large.copy_footprint();
    assert!(
        footprint.bytes > 0,
        "the copied integer really owns limb storage"
    );
    let mut paid = Budget::admitting();
    let copy = held
        .clone_value_with_budget(
            &Value::Integer(large.clone()),
            IdentityLimits::default(),
            &mut paid,
            &Cancel::new(),
        )
        .unwrap();
    assert!(matches!(copy, Value::Integer(value) if value == large));
    assert_eq!(paid.storage, footprint.bytes);
    let mut denied = Budget {
        storage_bound: footprint.bytes - 1,
        ..Budget::admitting()
    };
    assert!(matches!(
        held.clone_value_with_budget(
            &Value::Integer(large),
            IdentityLimits::default(),
            &mut denied,
            &Cancel::new()
        ),
        Err(ModelKeyError::Denied)
    ));
    let value = filament_exact::OptionValue::from_admitted(
        filament_exact::ValueType::Boolean,
        Some(Value::Boolean(true)),
    );
    let mut paid = Budget {
        storage_bound: 0,
        ..Budget::admitting()
    };
    let copied = held
        .clone_value_with_budget(&value, IdentityLimits::default(), &mut paid, &Cancel::new())
        .unwrap();
    let (Value::Option(original), Value::Option(copied)) = (&value, &copied) else {
        panic!("original option shell");
    };
    assert!(filament_exact::ValueArc::ptr_eq(original, copied));
    assert_eq!(paid.storage, 0, "the immutable Arc payload is shared");
    let mut denied = Budget {
        integer_bound: 1,
        ..Budget::admitting()
    };
    assert!(matches!(
        held.clone_rational_with_budget(
            &exact(1, 2),
            IdentityLimits::default(),
            &mut denied,
            &Cancel::new()
        ),
        Err(ModelKeyError::Denied)
    ));
}
