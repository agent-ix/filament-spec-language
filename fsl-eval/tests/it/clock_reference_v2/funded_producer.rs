// SPDX-License-Identifier: AGPL-3.0-or-later
//! Admission of the original Clock identity writer with genuine native DATA.

use std::cell::{Cell, RefCell};

use filament_exact::{
    Cancel, Charge, ChargePoint, EffectiveId, Integer, IntegerDecimalBudget, NodeKey,
    NodeKeyConstructionError, ObjectReference, Reservation, ReservationDenied, UnitId, Value,
    ValueType,
};
use fsl_foundation::budget::{BudgetStop, DiagnosticBudget, DiagnosticPreparationBudget};
use fsl_semantics::model::clock_reference::identity::{IdentityError, PlaceIdentity};
use fsl_semantics::model::clock_reference::{encode_identity, encode_identity_text_with};
use ix_trace_rs::trace;

use super::{
    capture, clock_reference_admission_fixture, expected_place, identity, owner, snapshot,
    CheckedPackage, ModelNormalizationLimits, ObservationLimits, QSlots, StateModel, LIMITS,
};

struct Admission<'a> {
    owner: &'a DiagnosticBudget,
    denied: &'a RefCell<Option<BudgetStop>>,
    capacity_calls: &'a Cell<usize>,
}
impl Admission<'_> {
    fn finish(&self, result: Result<(), BudgetStop>) -> Result<(), ReservationDenied> {
        result.map_err(|cause| {
            if self.denied.borrow().is_none() {
                *self.denied.borrow_mut() = Some(cause);
            }
            ReservationDenied
        })
    }
}
impl Reservation for Admission<'_> {
    fn reserve(&mut self, bytes: usize) -> Result<(), ReservationDenied> {
        if self.denied.borrow().is_some() {
            return Err(ReservationDenied);
        }
        self.finish(
            self.owner
                .retain(u64::try_from(bytes).expect("native fixture size")),
        )
    }
}
impl IntegerDecimalBudget for Admission<'_> {
    fn work(&mut self, units: u64) -> Result<(), ReservationDenied> {
        if self.denied.borrow().is_some() {
            return Err(ReservationDenied);
        }
        self.finish(
            self.owner
                .charge(Charge::new(ChargePoint::GraphEdge).work(Integer::from(units))),
        )
    }
}

impl DiagnosticPreparationBudget for Admission<'_> {
    fn construct_type_input(
        &mut self,
        _: &mut dyn FnMut(
            &mut dyn fsl_foundation::budget::DiagnosticPreparationBudget,
        )
            -> Result<filament_exact::ValueType, filament_exact::ReservationDenied>,
    ) -> Result<filament_exact::ValueType, filament_exact::ReservationDenied> {
        unreachable!("this fixture never invokes an original fresh descriptor factory")
    }
    fn retain_value_input(&mut self, _: &Value) -> Result<(), ReservationDenied> {
        unreachable!("the original text encoder copies no native Value")
    }
    fn retain_reference_input(&mut self, _: &ObjectReference) -> Result<(), ReservationDenied> {
        unreachable!("the original text encoder borrows its actual owner")
    }
    fn retain_enum_members_input(
        &mut self,
        _: &filament_semantic_value::enumeration::EnumMemberIndex,
    ) -> Result<(), filament_exact::ReservationDenied> {
        unreachable!("this exact native component does not copy an equality enum index")
    }

    fn retain_type_input(&mut self, _: &ValueType) -> Result<(), ReservationDenied> {
        unreachable!("no descriptor copy in the original text encoder")
    }
    fn retain_node_input(&mut self, _: &NodeKey) -> Result<(), ReservationDenied> {
        unreachable!("no node copy in the original text encoder")
    }
    fn retain_effective_input(&mut self, _: &EffectiveId) -> Result<(), ReservationDenied> {
        unreachable!("no effective identity copy in the original text encoder")
    }
    fn retain_unit_input(&mut self, _: &UnitId) -> Result<(), ReservationDenied> {
        unreachable!("no unit copy in the original text encoder")
    }
    fn construct_node_input(
        &mut self,
        _: &mut dyn FnMut(
            &mut dyn FnMut(usize) -> Result<(), ReservationDenied>,
        ) -> Result<NodeKey, NodeKeyConstructionError<ReservationDenied>>,
    ) -> Result<NodeKey, NodeKeyConstructionError<ReservationDenied>> {
        unreachable!("no node construction in the original text encoder")
    }
    fn permit_allocation(&mut self, _: usize) -> Result<(), ReservationDenied> {
        self.work(0)?;
        self.capacity_calls.set(self.capacity_calls.get() + 1);
        Ok(())
    }
}

fn with_native_data(run: impl FnOnce(&filament_exact::ObjectReference, &PlaceIdentity, &str)) {
    let checked = clock_reference_admission_fixture(false, QSlots::None);
    let package = CheckedPackage::link(checked.graph);
    let model = StateModel::new(
        package.graph().model_inputs(),
        package.graph().scope().types(),
        &checked.packages,
        ModelNormalizationLimits::default(),
    )
    .expect("original checked model");
    let seed = snapshot(&expected_place("c1", "x"), &expected_place("c2", "x"), true);
    let (state, _) = model
        .admit_initial(&seed, &identity(), ObservationLimits::default())
        .expect("actual v2 initial state");
    let observation = model
        .observation(&state, identity())
        .expect("original actual observation");
    let owner = owner(&observation.environment, "c1");
    let Value::ClockReference(reference) = capture(&package, &checked.packages, &seed, 0, "c1")
    else {
        panic!("actual ref(call.x) produces native Clock DATA");
    };
    let identity =
        PlaceIdentity::decode(reference.text(), filament_canonical::Limits::new(1_000_000))
            .expect("the original codec accepts genuine generated DATA");
    run(&owner, &identity, reference.text());
}

#[trace("FR-106-AC-80", "FR-226-AC-13")]
#[test]
fn funded_native_clock_text_equals_the_original_retained_conversion() {
    with_native_data(|native_owner, identity, actual_text| {
        let limits = filament_canonical::Limits::new(1_000_000);
        let original =
            encode_identity(native_owner, identity, limits).expect("original native conversion");
        let cancel = Cancel::new();
        let owner = DiagnosticBudget::new(1_000_000, LIMITS, &cancel);
        let denied = RefCell::new(None);
        let text = encode_identity_text_with(
            native_owner,
            identity,
            limits,
            &mut Admission {
                owner: &owner,
                denied: &denied,
                capacity_calls: &Cell::new(0),
            },
        )
        .expect("the funded original codec completes");
        assert_eq!(text, original.object().as_str());
        assert_eq!(text, actual_text, "same actual place/owner/population data");
        assert_eq!(original.universe(), native_owner.universe());
        assert!(denied.borrow().is_none());
        assert!(owner.usage().retained_bytes > 0);
        assert!(owner.usage().work_units > 0);
    });
}

#[trace("FR-106-AC-80", "FR-226-AC-13")]
#[test]
fn denied_native_clock_writer_growth_keeps_its_actual_owner_and_prefix() {
    with_native_data(|native_owner, identity, actual_text| {
        let cancel = Cancel::new();
        let owner = DiagnosticBudget::new(0, LIMITS, &cancel);
        let denied = RefCell::new(None);
        let result = encode_identity_text_with(
            native_owner,
            identity,
            filament_canonical::Limits::new(1_000_000),
            &mut Admission {
                owner: &owner,
                denied: &denied,
                capacity_calls: &Cell::new(0),
            },
        );
        assert!(
            matches!(result, Err(IdentityError::Canonical(filament_canonical::Error::AdmissionDenied {
                request: filament_canonical::ReservationRequest::Initialized { bytes, .. },
            })) if bytes > 0)
        );
        assert!(
            matches!(denied.into_inner(), Some(BudgetStop::Limit(limit)) if limit.setting() == fsl_foundation::setting::Setting::AnalysisRetainedBytes && limit.configured_bound() == 0 && limit.actual() > 0)
        );
        assert_eq!(
            owner.usage().retained_bytes,
            0,
            "the denied initialized data did not consume its charge"
        );
        assert!(
            owner.usage().work_units > 0,
            "already admitted validation work remains accounted"
        );
        assert_eq!(
            encode_identity(
                native_owner,
                identity,
                filament_canonical::Limits::new(1_000_000)
            )
            .expect("original admitted input remains intact")
            .object()
            .as_str(),
            actual_text
        );
    });
}

#[trace("FR-106-AC-80", "FR-226-AC-13")]
#[test]
fn native_clock_encoder_exact_initialized_cost_keeps_original_data_and_first_stop() {
    with_native_data(|native_owner, identity, actual_text| {
        let request = Cancel::new();
        let _polls = request.count_charges();
        let probe = DiagnosticBudget::new(1_000_000, LIMITS, &request);
        let denied = RefCell::new(None);
        let capacity_calls = Cell::new(0);
        assert_eq!(
            encode_identity_text_with(
                native_owner,
                identity,
                filament_canonical::Limits::new(1_000_000),
                &mut Admission {
                    owner: &probe,
                    denied: &denied,
                    capacity_calls: &capacity_calls
                }
            )
            .unwrap(),
            actual_text,
        );
        let exact = probe.usage().retained_bytes;
        assert!(
            exact > u64::try_from(actual_text.len()).unwrap(),
            "the real native temporary and output buffers also have initialized ownership"
        );
        assert!(capacity_calls.get() > 0);
        for bound in [0, exact - 1, exact, exact + 1] {
            let owner = DiagnosticBudget::new(bound, LIMITS, &request);
            let denied = RefCell::new(None);
            let calls = Cell::new(0);
            let mut admission = Admission {
                owner: &owner,
                denied: &denied,
                capacity_calls: &calls,
            };
            let result = encode_identity_text_with(
                native_owner,
                identity,
                filament_canonical::Limits::new(1_000_000),
                &mut admission,
            );
            if bound >= exact {
                assert_eq!(result.unwrap(), actual_text);
                assert_eq!(owner.usage().retained_bytes, exact);
                assert!(denied.borrow().is_none());
            } else {
                assert!(matches!(
                    result,
                    Err(IdentityError::Canonical(
                        filament_canonical::Error::ReservationDenied { .. }
                            | filament_canonical::Error::AdmissionDenied {
                                request: filament_canonical::ReservationRequest::Initialized { .. },
                            }
                    ))
                ));
                assert!(
                    matches!(&*denied.borrow(), Some(BudgetStop::Limit(original))
                    if original.setting() == fsl_foundation::setting::Setting::AnalysisRetainedBytes
                        && original.configured_bound() == bound)
                );
                assert!(owner.usage().retained_bytes <= bound);
                let first = denied.borrow().clone();
                owner.cancel(filament_exact::CancelCause::Requested);
                assert!(encode_identity_text_with(
                    native_owner,
                    identity,
                    filament_canonical::Limits::new(1_000_000),
                    &mut admission
                )
                .is_err());
                assert_eq!(*denied.borrow(), first);
            }
        }
        assert_eq!(request.charges(), 0);
        assert_eq!(request.tripped(), None);
    });
}

#[trace("FR-226-AC-13")]
#[test]
fn native_clock_encoder_keeps_original_work_cancel_and_owner_mismatch_prefixes() {
    with_native_data(|native_owner, identity, actual_text| {
        let request = Cancel::new();
        let _polls = request.count_charges();
        for cancelled in [false, true] {
            let mut limits = LIMITS;
            if !cancelled {
                limits.work_units = 0;
            }
            let owner = DiagnosticBudget::new(1_000_000, limits, &request);
            if cancelled {
                owner.cancel(filament_exact::CancelCause::Requested);
            }
            let denied = RefCell::new(None);
            let calls = Cell::new(0);
            let result = encode_identity_text_with(
                native_owner,
                identity,
                filament_canonical::Limits::new(1_000_000),
                &mut Admission {
                    owner: &owner,
                    denied: &denied,
                    capacity_calls: &calls,
                },
            );
            assert!(matches!(
                result,
                Err(IdentityError::Canonical(
                    filament_canonical::Error::ReservationDenied { requested: 0 }
                ))
            ));
            if cancelled {
                assert_eq!(
                    *denied.borrow(),
                    Some(BudgetStop::Cancelled(
                        filament_exact::CancelCause::Requested
                    ))
                );
            } else {
                assert!(
                    matches!(&*denied.borrow(), Some(BudgetStop::Accounting(original))
                    if original.limit_kind == filament_exact::LimitKind::WorkUnits
                        && original.limit == 0 && original.consumed == 0)
                );
            }
            assert_eq!(owner.usage().retained_bytes, 0);
            assert_eq!(calls.get(), 0);
        }
        let mut mismatched = identity.clone();
        mismatched.owner.push('x');
        let owner = DiagnosticBudget::new(1_000_000, LIMITS, &request);
        let denied = RefCell::new(None);
        let calls = Cell::new(0);
        assert!(matches!(
            encode_identity_text_with(
                native_owner,
                &mismatched,
                filament_canonical::Limits::new(1_000_000),
                &mut Admission {
                    owner: &owner,
                    denied: &denied,
                    capacity_calls: &calls
                }
            ),
            Err(IdentityError::Malformed)
        ));
        assert!(matches!(
            encode_identity(
                native_owner,
                &mismatched,
                filament_canonical::Limits::new(1_000_000)
            ),
            Err(IdentityError::Malformed)
        ));
        assert_eq!(owner.usage().retained_bytes, 0);
        assert_eq!(calls.get(), 0);
        assert!(denied.borrow().is_none());
        assert_eq!(
            identity
                .encode(filament_canonical::Limits::new(1_000_000))
                .unwrap(),
            actual_text
        );
        assert_eq!(request.charges(), 0);
        assert_eq!(request.tripped(), None);
    });
}

#[trace("FR-106-AC-80", "FR-226-AC-13")]
#[test]
fn native_clock_encoder_original_identity_limit_precedes_later_local_cancel() {
    with_native_data(|native_owner, identity, actual_text| {
        let request = Cancel::new();
        let _polls = request.count_charges();
        let owner = DiagnosticBudget::new(1_000_000, LIMITS, &request);
        let denied = RefCell::new(None);
        let calls = Cell::new(0);
        let result = encode_identity_text_with(
            native_owner,
            identity,
            filament_canonical::Limits::new(0),
            &mut Admission {
                owner: &owner,
                denied: &denied,
                capacity_calls: &calls,
            },
        );
        owner.cancel(filament_exact::CancelCause::Requested);
        assert!(
            matches!(result, Err(IdentityError::Canonical(filament_canonical::Error::Limit(original)))
            if original.kind == filament_canonical::LimitKind::CanonicalBytes
                && original.bound == 0 && original.required == 1)
        );
        assert!(
            denied.borrow().is_none(),
            "native byte ceiling is not an owner denial"
        );
        assert_eq!(owner.usage().retained_bytes, 0);
        assert_eq!(calls.get(), 0);
        assert_eq!(
            identity
                .encode(filament_canonical::Limits::new(1_000_000))
                .unwrap(),
            actual_text
        );
        assert_eq!(request.charges(), 0);
        assert_eq!(request.tripped(), None);
    });
}
