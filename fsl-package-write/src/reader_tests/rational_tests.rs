// SPDX-License-Identifier: AGPL-3.0-or-later
//! Component qualification of the reached native Rational factory. These
//! controls do not qualify whole prepared-entry retention or the H producer.

use filament_exact::{
    Cancel, CancelCause, Charge, ChargePoint, EffectiveId, InjectedDenial, Integer,
    IntegerDecimalBudget, NodeKey, NodeKeyConstructionError, Rational, Reservation,
    ReservationDenied, ScalarLimits, UnitId, ValueType,
};
use fsl_foundation::budget::{
    BudgetStop, DiagnosticBudget, DiagnosticPreparationBudget, DiagnosticStop,
};
use ix_trace_rs::trace;

use fsl_package_read::reader_protocol_projection::preparation::caller::PreparationCaller;
use fsl_package_read::reader_protocol_projection::preparation::rational::construct;
use fsl_package_read::BareProtocolPreparationError;

const BIG: &str = "340282366920938463463374607431768211457";

/// Fixture input admission is outside the measured diagnostic invocation.
/// The native parts come from the real emitted, strictly admitted package;
/// no CheckedTerm or runtime Value is fabricated from JSON in this control.
fn admitted_parts(literal: &str) -> (Integer, Integer) {
    let source =
        format!("function f using v(): Rational[-{BIG}, {BIG}; 1, 97] pure {{ {literal} }}\n");
    let (_, checked) = crate::emit::tests::package_from_text(&source);
    let emission = crate::emit(
        &checked,
        &crate::EmitRequest::new(fsl_package_base::EmitLimits::new(1 << 20)),
    )
    .expect("the real typed literal emits");
    let package = match filament_contract_model::read_checked_package(
        emission.package().bytes(),
        fsl_package_base::V2ReadLimits::fixture().for_ir(),
        emission.evidence(),
    ) {
        filament_contract_model::CheckedPackageDispatchResult::AdmittedV2(package) => package,
        other => panic!("the real emitted literal is strictly admitted: {other:?}"),
    };
    for node in &package.resolved_graph().nodes {
        if let Some(filament_contract_model::CheckedLiteralRead {
            value:
                filament_contract_model::CheckedLiteralValue::Rational {
                    numerator,
                    denominator,
                },
            ..
        }) = node.body.literal_read()
        {
            return (numerator, denominator);
        }
    }
    panic!("the emitted function retains a native Rational literal");
}

fn limits(work: u64) -> ScalarLimits {
    ScalarLimits {
        integer_bits: 256,
        decimal_digits: 256,
        scale_expansion: 256,
        text_input_bytes: 1024,
        text_scalars: 1024,
        normalized_scalars: 1024,
        unit_edges: 1024,
        value_occurrences: 1024,
        work_units: work,
        result_units: 1024,
        projection_bytes: 1024,
    }
}

/// This component calls only primitive admission. A type/node/effective/unit
/// hook would be a setup error: whole preparation uses the real retainer and
/// is qualified separately. There is no no-op backing ledger in this fixture.
struct Input {
    owner: DiagnosticBudget,
    stopped: Option<BudgetStop>,
    first_request: Option<usize>,
    permissions: usize,
    cancel_on_permission: Option<(usize, CancelCause)>,
}
impl Input {
    fn new(owner: &DiagnosticBudget) -> Self {
        Self {
            owner: owner.clone(),
            stopped: None,
            first_request: None,
            permissions: 0,
            cancel_on_permission: None,
        }
    }
    fn admitted(&mut self, result: Result<(), BudgetStop>) -> Result<(), ReservationDenied> {
        result.map_err(|original| {
            if self.stopped.is_none() {
                self.stopped = Some(original);
            }
            ReservationDenied
        })
    }
}
impl Reservation for Input {
    fn reserve(&mut self, bytes: usize) -> Result<(), ReservationDenied> {
        self.first_request.get_or_insert(bytes);
        self.admitted(
            self.owner
                .retain(u64::try_from(bytes).expect("fixture block request fits")),
        )
    }
}
impl IntegerDecimalBudget for Input {
    fn work(&mut self, units: u64) -> Result<(), ReservationDenied> {
        self.admitted(
            self.owner
                .charge(Charge::new(ChargePoint::GraphEdge).work(Integer::from(units))),
        )
    }
}
impl DiagnosticPreparationBudget for Input {
    fn construct_type_input(
        &mut self,
        _: &mut dyn FnMut(
            &mut dyn fsl_foundation::budget::DiagnosticPreparationBudget,
        )
            -> Result<filament_exact::ValueType, filament_exact::ReservationDenied>,
    ) -> Result<filament_exact::ValueType, filament_exact::ReservationDenied> {
        unreachable!("this fixture never invokes an original fresh descriptor factory")
    }
    fn retain_value_input(&mut self, _: &filament_exact::Value) -> Result<(), ReservationDenied> {
        panic!("the Rational factory does not copy a Value");
    }
    fn retain_reference_input(
        &mut self,
        _: &filament_exact::ObjectReference,
    ) -> Result<(), ReservationDenied> {
        panic!("the Rational factory does not copy a reference");
    }
    fn retain_enum_members_input(
        &mut self,
        _: &filament_semantic_value::enumeration::EnumMemberIndex,
    ) -> Result<(), filament_exact::ReservationDenied> {
        unreachable!("this exact native component does not copy an equality enum index")
    }

    fn retain_type_input(&mut self, _: &ValueType) -> Result<(), ReservationDenied> {
        panic!("the Rational factory does not copy a type descriptor");
    }
    fn retain_node_input(&mut self, _: &NodeKey) -> Result<(), ReservationDenied> {
        panic!("the Rational factory does not copy a node");
    }
    fn retain_effective_input(&mut self, _: &EffectiveId) -> Result<(), ReservationDenied> {
        panic!("the Rational factory does not copy an effective identity");
    }
    fn retain_unit_input(&mut self, _: &UnitId) -> Result<(), ReservationDenied> {
        panic!("the Rational factory does not copy a unit");
    }
    fn permit_allocation(&mut self, _: usize) -> Result<(), ReservationDenied> {
        self.work(0)?;
        self.permissions += 1;
        if let Some((at, cause)) = self.cancel_on_permission {
            if self.permissions == at {
                // Cancellation arrives after this actual permission was
                // admitted, before the native final allocation finishes.
                self.owner.cancel(cause);
            }
        }
        Ok(())
    }
    fn construct_node_input(
        &mut self,
        _: &mut dyn FnMut(
            &mut dyn FnMut(usize) -> Result<(), ReservationDenied>,
        ) -> Result<NodeKey, NodeKeyConstructionError<ReservationDenied>>,
    ) -> Result<NodeKey, NodeKeyConstructionError<ReservationDenied>> {
        panic!("the Rational factory does not construct a node");
    }
}

#[trace("FR-226-AC-17")]
#[test]
fn admitted_rational_parts_keep_native_data_at_the_normalization_work_boundary() {
    // These totals are calculated from the fixture's native bit lengths,
    // independently of plan(): four input-inspection charges, the original
    // operand charge's one work unit, and the published N envelope. Inline
    // minimum uses (128,1), the signed case (2,2), coprime (6,7), and the
    // multi-digit case (129,7). Other constructor resources are sufficient.
    for (literal, total) in [
        (
            "rational(-170141183460469231731687303715884105728, 1)",
            11_845,
        ),
        ("rational(-3, 2)", 613),
        ("rational(35, 64)", 1_189),
        (
            "rational(340282366920938463463374607431768211457, 97)",
            15_869,
        ),
    ] {
        let (numerator, denominator) = admitted_parts(literal);
        let original = Rational::new(numerator.clone(), denominator.clone())
            .expect("the already admitted literal has nonzero denominator");
        for bound in [total - 1, total, total + 1] {
            let request = Cancel::new();
            let _counting = request.count_charges();
            let owner = DiagnosticBudget::new(1 << 20, limits(bound), &request);
            let mut input = Input::new(&owner);
            owner.with_invocation_meter(|meter| {
                let caller = PreparationCaller::new(&mut input, meter);
                let result = construct(
                    &numerator,
                    &denominator,
                    &mut caller.meter.borrow_mut(),
                    &caller,
                );
                if bound < total {
                    assert!(
                        result.is_err(),
                        "the required normalization prepayment is denied"
                    );
                    assert!(
                        matches!(caller.take_failure(), Some(BareProtocolPreparationError::Native(stop))
                        if matches!(&*stop, DiagnosticStop::KernelAccounting { record, configured_limit }
                        if record.charge_point == ChargePoint::RationalArithmeticNormalize
                        && record.consumed == 5 && *configured_limit == bound
                        && record.next_charge == Integer::from(total - 5)))
                    );
                    assert_eq!(owner.usage().work_units, 5);
                } else {
                    let value = match result {
                        Ok(Some(value)) => value,
                        Ok(None) => panic!("the admitted nonzero literal produces a Rational"),
                        Err(_) => panic!("sufficient native work admits construction"),
                    };
                    assert_eq!(value, original);
                    assert!(caller.take_failure().is_none());
                    assert_eq!(owner.usage().work_units, total);
                }
            });
            assert_eq!(request.tripped(), None);
            assert_eq!(
                request.charges(),
                0,
                "diagnostics never poll the verdict token"
            );
        }
        assert_eq!(numerator, *original.numerator());
        assert_eq!(denominator, *original.denominator());
    }
}

#[trace("FR-226-AC-17")]
#[test]
fn native_normalization_denial_keeps_the_original_record_and_configured_grant() {
    let (numerator, denominator) = admitted_parts("rational(35, 64)");
    let request = Cancel::new();
    let owner = DiagnosticBudget::new(1 << 20, limits(100_000), &request);
    let mut input = Input::new(&owner);
    owner.with_invocation_meter(|original| {
        // The original meter clone shares its request owner/cancel. This is
        // native fault injection, not a replacement allowance or work scope.
        let mut injected = original.clone().with_injected_denial(InjectedDenial {
            point: ChargePoint::RationalArithmeticNormalize,
            occurrence: std::num::NonZeroU64::new(1).unwrap(),
        });
        let caller = PreparationCaller::new(&mut input, &mut injected);
        assert!(construct(
            &numerator,
            &denominator,
            &mut caller.meter.borrow_mut(),
            &caller
        )
        .is_err());
        assert!(
            matches!(caller.take_failure(), Some(BareProtocolPreparationError::Native(stop))
            if matches!(&*stop, DiagnosticStop::KernelAccounting { record, configured_limit }
            if *configured_limit == 100_000 && record.limit == 5 && record.consumed == 5
            && record.next_charge == Integer::from(1_184_u64)
            && record.charge_point == ChargePoint::RationalArithmeticNormalize))
        );
    });
}

#[trace("FR-226-AC-17")]
#[test]
fn a_denied_limb_request_returns_no_rational_and_keeps_the_first_owner_stop() {
    let (numerator, denominator) = admitted_parts(&format!("rational({BIG}, 97)"));
    let owner = DiagnosticBudget::new(0, limits(100_000), &Cancel::new());
    let mut input = Input::new(&owner);
    owner.with_invocation_meter(|meter| {
        let caller = PreparationCaller::new(&mut input, meter);
        assert!(construct(
            &numerator,
            &denominator,
            &mut caller.meter.borrow_mut(),
            &caller
        )
        .is_err());
        assert!(matches!(
            caller.take_failure(),
            Some(BareProtocolPreparationError::Identity(
                fsl_package_base::wire_id::WireGraphPreparationError::Denied
            ))
        ));
    });
    let requested =
        u64::try_from(input.first_request.expect("a real limb block is required")).unwrap();
    assert_eq!(input.stopped, Some(owner.retain(requested).unwrap_err()));
    assert_eq!(
        input.permissions, 0,
        "denial precedes the native allocator permission"
    );
    assert_eq!(owner.usage().retained_bytes, 0);
}

#[trace("FR-226-AC-17")]
#[test]
fn original_diagnostic_cancellation_is_observed_before_and_after_native_construction() {
    let (numerator, denominator) = admitted_parts(&format!("rational({BIG}, 97)"));
    struct Requests(usize);
    impl Reservation for Requests {
        fn reserve(&mut self, _: usize) -> Result<(), ReservationDenied> {
            self.0 += 1;
            Ok(())
        }
    }
    // The original native factory determines its own requests. No second
    // gcd/division implementation or guessed allocation count is an oracle.
    let mut requests = Requests(0);
    Rational::new_reserved(&numerator, &denominator, &mut requests).unwrap();
    assert!(requests.0 > 0);
    for cause in [CancelCause::Requested, CancelCause::Deadline] {
        for after in [false, true] {
            let request = Cancel::new();
            let _counting = request.count_charges();
            let owner = DiagnosticBudget::new(1 << 20, limits(100_000), &request);
            let mut input = Input::new(&owner);
            if after {
                input.cancel_on_permission = Some((requests.0, cause));
            } else {
                owner.cancel(cause);
            }
            owner.with_invocation_meter(|meter| {
                let caller = PreparationCaller::new(&mut input, meter);
                assert!(construct(
                    &numerator,
                    &denominator,
                    &mut caller.meter.borrow_mut(),
                    &caller
                )
                .is_err());
                assert!(
                    matches!(caller.take_failure(), Some(BareProtocolPreparationError::Native(stop))
                    if matches!(*stop, DiagnosticStop::Budget(BudgetStop::Cancelled(actual))
                    if actual == cause))
                );
            });
            assert_eq!(input.permissions, if after { requests.0 } else { 0 });
            assert_eq!(owner.usage().work_units, if after { 15_869 } else { 0 });
            assert_eq!(request.tripped(), None);
            assert_eq!(request.charges(), 0);
        }
    }
}
