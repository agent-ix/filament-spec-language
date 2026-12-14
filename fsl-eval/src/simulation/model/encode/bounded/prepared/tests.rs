// SPDX-License-Identifier: AGPL-3.0-or-later
//! Current native keys and original owner admission, including genuine COW.

use super::*;
use crate::simulation::model::origin_custody_tests::{
    cell, fixture, observe, parent_has_population,
};
use filament_exact::{
    CancelCause, Charge, ChargePoint, Incomplete, LimitKind, Meter, Reservation, ScalarLimits,
};
use ix_trace_rs::trace;

struct Caller<'a> {
    meter: &'a mut Meter,
    first: Option<Incomplete>,
    emitted: usize,
}
impl Caller<'_> {
    fn charge(&mut self, value: Charge) -> Result<(), ReservationDenied> {
        self.meter.charge(value).map_err(|stop| {
            self.first.get_or_insert(stop);
            ReservationDenied
        })
    }
}
impl Reservation for Caller<'_> {
    fn reserve(&mut self, bytes: usize) -> Result<(), ReservationDenied> {
        self.charge(Charge::new(ChargePoint::GraphResultRetain).results(bytes as u64))
    }
}
impl IntegerDecimalBudget for Caller<'_> {
    fn work(&mut self, units: u64) -> Result<(), ReservationDenied> {
        self.charge(Charge::new(ChargePoint::GraphEdge).work(Integer::from(units)))
    }
}
impl ModelKeyBudget for Caller<'_> {
    fn integer(&mut self, value: &Integer) -> Result<(), ReservationDenied> {
        self.charge(
            Charge::new(ChargePoint::GraphResultRetain)
                .size(LimitKind::IntegerBits, value.magnitude_bits()),
        )
    }
}
impl ModelKeyResultBudget for Caller<'_> {
    fn emitted_key_bytes(&mut self, bytes: usize) -> Result<(), ReservationDenied> {
        self.charge(Charge::new(ChargePoint::GraphResultRetain).results(bytes as u64))?;
        self.emitted += bytes;
        Ok(())
    }
}
fn limits() -> ScalarLimits {
    let mut limits = fsl_semantics::check::SCALAR_LIMITS_UNLIMITED;
    limits.work_units = 1_000_000;
    limits.result_units = 1_000_000;
    limits
}
fn caller(meter: &mut Meter) -> Caller<'_> {
    Caller {
        meter,
        first: None,
        emitted: 0,
    }
}

#[trace("FR-120-AC-42")]
#[test]
fn prepared_keys_keep_current_state_and_equal_value_write_custody_live() {
    fixture(|source, bare| {
        for system in [&source, &bare] {
            let state = &system.initial_base[0];
            let identity = IdentityLimits::default();
            let cancel = Cancel::new();
            let mut meter = Meter::new(limits()).with_cancel(cancel.clone());
            meter
                .charge(Charge::new(ChargePoint::GraphEdge).work(Integer::from(5_u64)))
                .unwrap();
            let mut owner = caller(&mut meter);
            let expected = system
                .state_key_bytes_with_budget(state, identity, &mut owner, &cancel)
                .unwrap();
            let mut encoder = system
                .state_key_encoder(identity, &mut owner, &cancel)
                .unwrap();
            let before = owner.meter.consumed(LimitKind::WorkUnits);
            let cold = encoder
                .encode(state, ModelKeyPurpose::Temporary(&mut owner), &cancel)
                .unwrap();
            let cold_work = owner.meter.consumed(LimitKind::WorkUnits) - before;
            let before = owner.meter.consumed(LimitKind::WorkUnits);
            let warm = encoder
                .encode(state, ModelKeyPurpose::Temporary(&mut owner), &cancel)
                .unwrap();
            let warm_work = owner.meter.consumed(LimitKind::WorkUnits) - before;
            assert_eq!(cold, expected);
            assert_eq!(warm, expected);
            assert!(
                0 < warm_work && warm_work < cold_work,
                "cold={cold_work}, warm={warm_work}"
            );
            assert_eq!(
                owner.emitted, 0,
                "temporary fragments and keys emit no results"
            );

            let scalar = cell(system, "versionNumber");
            let mut changed = state.clone();
            changed.set_cell(&scalar, Some(Value::Integer(Integer::from(2_u64))));
            let changed_native = system
                .state_key_bytes_with_budget(&changed, identity, &mut owner, &cancel)
                .unwrap();
            let changed_prepared = encoder
                .encode(&changed, ModelKeyPurpose::Temporary(&mut owner), &cancel)
                .unwrap();
            assert_eq!(changed_prepared, changed_native);
            assert_ne!(
                changed_prepared, expected,
                "current values are never memoized"
            );

            let parent = cell(system, "parent");
            let mut rewritten = state.clone();
            rewritten.set_cell(&parent, Some(rewritten.cell(&parent).unwrap().clone()));
            assert!(parent_has_population(
                system,
                state,
                &observe(system, state)
            ));
            assert!(
                !parent_has_population(system, &rewritten, &observe(system, &rewritten)),
                "native owner sees the real same-value write's shadow"
            );
            let before = owner.meter.consumed(LimitKind::WorkUnits);
            assert_eq!(
                encoder
                    .encode(&rewritten, ModelKeyPurpose::Temporary(&mut owner), &cancel)
                    .unwrap(),
                expected
            );
            assert!(
                owner.meter.consumed(LimitKind::WorkUnits) > before,
                "equal bytes still require fresh state projection"
            );
            let emitted = encoder
                .encode(state, ModelKeyPurpose::Emitted(&mut owner), &cancel)
                .unwrap();
            assert_eq!(emitted, expected);
            assert_eq!(
                owner.emitted,
                emitted.len(),
                "only actual final key bytes reach the callback"
            );
            assert!(owner.first.is_none());
        }
    });
}

fn declaration(
    scope: &Scope<'_>,
    fragments: Option<&RefCell<Fragments>>,
    package: &str,
    node: &str,
) -> Result<Vec<u8>, ModelKeyError> {
    let mut value = match fragments {
        Some(fragments) => Bounded::with_fragments(scope, fragments),
        None => Bounded::new(scope),
    };
    value.scalar(Scalar::Declaration(
        crate::simulation::model::encode::DeclarationRecord { package, node },
    ))?;
    value.finish_bytes()
}

#[trace("FR-120-AC-42")]
#[test]
fn prepared_declaration_identity_compares_both_fields_and_survives_reordering() {
    let cancel = Cancel::new();
    let mut meter = Meter::new(limits()).with_cancel(cancel.clone());
    let mut owner = caller(&mut meter);
    let scope = Scope::admitted(
        IdentityLimits::default(),
        AdmittedBudget::Existing(&mut owner),
        &cancel,
    );
    let fragments = RefCell::new(Fragments(Vec::new()));
    let keys = [
        ("first/package", "same/node"),
        ("other/package", "same/node"),
        ("first/package", "other/node"),
    ];
    let mut written = Vec::new();
    for (package, node) in keys {
        let prepared = declaration(&scope, Some(&fragments), package, node).unwrap();
        assert_eq!(prepared, declaration(&scope, None, package, node).unwrap());
        written.push(prepared);
    }
    assert_ne!(written[0], written[1]);
    assert_ne!(written[0], written[2]);
    for ((package, node), expected) in keys.into_iter().zip(written).rev() {
        assert_eq!(
            declaration(&scope, Some(&fragments), package, node).unwrap(),
            expected
        );
    }
    assert_eq!(fragments.borrow().0.len(), 3);
}

#[trace("FR-120-AC-42")]
#[test]
fn preparation_keeps_original_work_storage_identity_and_cancel_stops() {
    fixture(|source, _bare| {
        let state = &source.initial_base[0];
        for (work, storage, precharged, cancelled) in [
            (0_u64, 1_000_000_u64, 0_u64, false),
            (3, 1_000_000, 3, false),
            (1_000_000, 0, 0, false),
            (1_000_000, 1_000_000, 0, true),
        ] {
            let cancel = Cancel::new();
            let mut bounds = limits();
            bounds.work_units = work;
            bounds.result_units = storage;
            let mut meter = Meter::new(bounds).with_cancel(cancel.clone());
            if precharged != 0 {
                meter
                    .charge(Charge::new(ChargePoint::GraphEdge).work(Integer::from(precharged)))
                    .unwrap();
            }
            let mut owner = caller(&mut meter);
            let prepared = source.state_key_encoder(IdentityLimits::default(), &mut owner, &cancel);
            if cancelled {
                cancel.cancel(CancelCause::Deadline);
            }
            let result = prepared.and_then(|mut encoder| {
                encoder.encode(state, ModelKeyPurpose::Temporary(&mut owner), &cancel)
            });
            if cancelled {
                assert!(
                    matches!(result, Err(ModelKeyError::Cancelled(CancelCause::Deadline))),
                    "{result:?}"
                );
            } else {
                assert!(matches!(result, Err(ModelKeyError::Denied)), "{result:?}");
                let first = owner.first.as_ref().unwrap();
                assert_eq!(
                    first.limit_kind,
                    if storage == 0 {
                        LimitKind::ResultUnits
                    } else {
                        LimitKind::WorkUnits
                    }
                );
                if work == precharged {
                    assert_eq!(first.consumed, precharged);
                }
            }
            assert_eq!(owner.emitted, 0);
        }
        let cancel = Cancel::new();
        let mut meter = Meter::new(limits()).with_cancel(cancel.clone());
        let mut owner = caller(&mut meter);
        let mut identity = IdentityLimits::default();
        identity.input_bytes = 1;
        let mut encoder = source
            .state_key_encoder(identity, &mut owner, &cancel)
            .unwrap();
        assert!(matches!(
            encoder.encode(state, ModelKeyPurpose::Temporary(&mut owner), &cancel),
            Err(ModelKeyError::Encoding(EncodingRefusal::Limit(_)))
        ));
        assert!(
            encoder.fragments.borrow().0.is_empty(),
            "failed preparation publishes no partial entry"
        );
    });
}

#[trace("FR-120-AC-42")]
#[test]
fn a_warm_fragment_lookup_preserves_the_same_precharged_denial() {
    let cancel = Cancel::new();
    let mut meter = Meter::new(limits()).with_cancel(cancel.clone());
    let mut owner = caller(&mut meter);
    let fragments = RefCell::new(Fragments(Vec::new()));
    {
        let scope = Scope::admitted(
            IdentityLimits::default(),
            AdmittedBudget::Existing(&mut owner),
            &cancel,
        );
        declaration(&scope, Some(&fragments), "first/package", "same/node").unwrap();
    }
    assert_eq!(fragments.borrow().0.len(), 1);
    let remaining = limits().work_units - owner.meter.consumed(LimitKind::WorkUnits);
    owner
        .meter
        .charge(Charge::new(ChargePoint::GraphEdge).work(Integer::from(remaining)))
        .unwrap();
    let scope = Scope::admitted(
        IdentityLimits::default(),
        AdmittedBudget::Existing(&mut owner),
        &cancel,
    );
    assert!(matches!(
        declaration(&scope, Some(&fragments), "first/package", "same/node"),
        Err(ModelKeyError::Denied)
    ));
    drop(scope);
    assert_eq!(owner.first.as_ref().unwrap().consumed, limits().work_units);
    assert_eq!(fragments.borrow().0.len(), 1);
    assert_eq!(owner.emitted, 0);
}

struct CancelOnEmission<'a> {
    base: Caller<'a>,
    cancel: Cancel,
    calls: usize,
}

impl Reservation for CancelOnEmission<'_> {
    fn reserve(&mut self, _: usize) -> Result<(), ReservationDenied> {
        // Ordinary physical permission has no declared result-byte quota.
        Ok(())
    }
}
impl IntegerDecimalBudget for CancelOnEmission<'_> {
    fn work(&mut self, units: u64) -> Result<(), ReservationDenied> {
        self.base.work(units)
    }
}
impl ModelKeyBudget for CancelOnEmission<'_> {
    fn integer(&mut self, value: &Integer) -> Result<(), ReservationDenied> {
        self.base.integer(value)
    }
}
impl ModelKeyResultBudget for CancelOnEmission<'_> {
    fn emitted_key_bytes(&mut self, bytes: usize) -> Result<(), ReservationDenied> {
        self.calls += 1;
        let result = self
            .base
            .charge(Charge::new(ChargePoint::GraphResultRetain).results(bytes as u64));
        if result.is_err() {
            self.cancel.cancel(CancelCause::Deadline);
        }
        result
    }
}

#[trace("FR-120-AC-42")]
#[test]
fn prepared_emitted_denial_keeps_the_real_first_stop_before_late_cancellation() {
    fixture(|source, _| {
        let state = &source.initial_base[0];
        let cancel = Cancel::new();
        let mut bounds = limits();
        bounds.result_units = 0;
        let mut meter = Meter::new(bounds).with_cancel(cancel.clone());
        meter
            .charge(Charge::new(ChargePoint::GraphEdge).work(Integer::from(5_u64)))
            .unwrap();
        let mut owner = CancelOnEmission {
            base: caller(&mut meter),
            cancel: cancel.clone(),
            calls: 0,
        };
        let expected = source
            .state_key_bytes_with_budget(state, IdentityLimits::default(), &mut owner, &cancel)
            .unwrap();
        let mut encoder = source
            .state_key_encoder(IdentityLimits::default(), &mut owner, &cancel)
            .unwrap();
        assert_eq!(
            encoder
                .encode(state, ModelKeyPurpose::Temporary(&mut owner), &cancel)
                .unwrap(),
            expected
        );
        assert_eq!(
            owner.calls, 0,
            "temporary preparation consumes no emitted grant"
        );
        assert!(owner.base.first.is_none());
        let before = owner.base.meter.consumed(LimitKind::WorkUnits);
        let result = encoder.encode(state, ModelKeyPurpose::Emitted(&mut owner), &cancel);
        assert!(matches!(result, Err(ModelKeyError::Denied)), "{result:?}");
        assert_eq!(owner.calls, 1, "stop at the first real final-output denial");
        let stop = owner
            .base
            .first
            .as_ref()
            .expect("the original native meter stop");
        assert_eq!(stop.limit_kind, LimitKind::ResultUnits);
        assert_eq!((stop.limit, stop.consumed), (0, 0));
        assert_eq!(stop.next_charge, Integer::from(1_u64));
        assert_eq!(stop.charge_point, ChargePoint::GraphResultRetain);
        // The key already returned its original denial. Observe the later
        // requested cancellation through the caller's native poll now.
        assert!(cancel.poll());
        assert_eq!(cancel.tripped(), Some(CancelCause::Deadline));
        assert!(owner.base.meter.consumed(LimitKind::WorkUnits) > before);
    });
}

#[trace("FR-120-AC-42")]
#[test]
fn prepared_ordered_writer_keeps_ordinary_semantic_post_action_cancellation() {
    let cancel = Cancel::new();
    let mut meter = Meter::new(limits()).with_cancel(cancel.clone());
    let mut owner = caller(&mut meter);
    let scope = Scope::admitted(
        IdentityLimits::default(),
        AdmittedBudget::Existing(&mut owner),
        &cancel,
    );
    let result = scope.canonical_preordered_using(OutputPurpose::Final, |_| {
        let error = scope.refuse(ModelKeyError::Unsupported("semantic contract failure"));
        cancel.cancel(CancelCause::Deadline);
        Err(error)
    });
    assert!(
        matches!(result, Err(ModelKeyError::Cancelled(CancelCause::Deadline))),
        "{result:?}"
    );
}
