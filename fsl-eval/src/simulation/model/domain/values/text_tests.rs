// SPDX-License-Identifier: AGPL-3.0-or-later
//! Original native Text clone admission, including legacy retained storage.

use filament_exact::{
    admit_text, admit_text_reserved, Cancel, CancelCause, Meter, Outcome, ScalarLimits, Text,
    TextPayload, TextProfile, TextProvenance, TextType, Value,
};
use fsl_foundation::budget::{BudgetStop, DiagnosticBudget};
use fsl_foundation::diagnostic::LimitExceeded;
use fsl_foundation::native_allocation::NoQuotaReservation;
use fsl_foundation::Setting;
use ix_trace_rs::trace;

pub(super) const LIMITS: ScalarLimits = ScalarLimits {
    integer_bits: 100_000,
    decimal_digits: 100_000,
    scale_expansion: 100_000,
    text_input_bytes: 100_000,
    text_scalars: 100_000,
    normalized_scalars: 100_000,
    unit_edges: 100_000,
    value_occurrences: 100_000,
    work_units: 100_000,
    result_units: 100_000,
    projection_bytes: 0,
};

// The ordinary input's actual native constructor is separate from the
// diagnostic copy/retention owner under test. No input bytes are transferred
// into that owner's ledger by the fixture.
pub(super) fn native_text(profile: TextProfile, reserved: bool) -> Text {
    let kind = TextType::new(0, 100, profile).expect("native text bounds");
    let mut meter = Meter::new(LIMITS);
    let completed = if reserved {
        let mut allocation = NoQuotaReservation;
        let payload = TextPayload::from_utf8_reserved("e\u{301}".as_bytes(), &mut allocation)
            .expect("native reserved payload");
        admit_text_reserved(payload, &kind, &mut meter, &mut allocation)
            .expect("native reserved storage")
    } else {
        let payload = TextPayload::from_source_literal("e\u{301}", r#""e\u0301""#);
        admit_text(&payload, &kind, &mut meter)
    };
    let Outcome::Completed(text) = completed else {
        panic!("the original native kernel admits the fixture");
    };
    assert_eq!(text.payload().as_str(), "e\u{301}");
    let expected = if profile == TextProfile::Nfc {
        "é"
    } else {
        "e\u{301}"
    };
    assert_eq!(text.retained(), expected);
    assert_eq!(
        text.retained_storage().is_some(),
        !reserved || profile == TextProfile::Nfc
    );
    text
}

pub(super) fn owned_text_bytes(text: &Text) -> u64 {
    let provenance = match text.payload().provenance() {
        TextProvenance::SourceLiteral(spelling) => spelling.len(),
        TextProvenance::Runtime => 0,
    };
    u64::try_from(
        text.payload().as_str().len() + text.retained_storage().map_or(0, str::len) + provenance,
    )
    .expect("finite fixture")
}

use super::Values;
use crate::simulation::model::{
    DiagnosticNodeBuild, DiagnosticValueAdmission, ModelKeyError, ModelKeyExpansionError,
};
use filament_exact::{
    Charge, ChargePoint, EffectiveId, Integer, IntegerDecimalBudget, NodeKey,
    NodeKeyConstructionError, Reservation, ReservationDenied, UnitId, ValueType,
};
use fsl_foundation::budget::DiagnosticPreparationBudget;

// This decorator lends the real request budget to the actual copy function.
// Scalar copies reach no shared node/type/container hooks. The real
// request budget is lent to both copy and reserved-Text controls below.
pub(super) struct CopyAdmission<'a> {
    pub(super) owner: &'a DiagnosticBudget,
    pub(super) stopped: Option<BudgetStop>,
    pub(super) arm_after_permission: Option<usize>,
    pub(super) cancel_at_permission: bool,
    pub(super) physical_requests: usize,
    pub(super) physical_bytes: usize,
    pub(super) fail_physical: bool,
}
impl CopyAdmission<'_> {
    fn finish(&mut self, result: Result<(), BudgetStop>) -> Result<(), ReservationDenied> {
        result.map_err(|original| {
            if self.stopped.is_none() {
                self.stopped = Some(original);
            }
            ReservationDenied
        })
    }
}
impl Reservation for CopyAdmission<'_> {
    fn reserve(&mut self, bytes: usize) -> Result<(), ReservationDenied> {
        self.finish(
            self.owner
                .retain(u64::try_from(bytes).expect("finite native copy")),
        )
    }
}
impl IntegerDecimalBudget for CopyAdmission<'_> {
    fn work(&mut self, units: u64) -> Result<(), ReservationDenied> {
        self.finish(
            self.owner
                .charge(Charge::new(ChargePoint::GraphEdge).work(Integer::from(units))),
        )
    }
}
impl fsl_semantics::model::footprint::FootprintBudget for CopyAdmission<'_> {
    fn admit_node_comparisons(
        &mut self,
        _: &NodeKey,
        _: &NodeKey,
        _: usize,
    ) -> Result<(), ReservationDenied> {
        panic!("Text clone compares no native nodes")
    }
}
impl DiagnosticPreparationBudget for CopyAdmission<'_> {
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
        panic!("the original scalar copy stage does not retain a second root")
    }
    fn retain_reference_input(
        &mut self,
        _: &filament_exact::ObjectReference,
    ) -> Result<(), ReservationDenied> {
        panic!("these scalar copy fixtures contain no standalone object reference")
    }
    fn retain_enum_members_input(
        &mut self,
        _: &filament_semantic_value::enumeration::EnumMemberIndex,
    ) -> Result<(), filament_exact::ReservationDenied> {
        unreachable!("this exact native component does not copy an equality enum index")
    }

    fn retain_type_input(&mut self, _: &ValueType) -> Result<(), ReservationDenied> {
        panic!("Text's type is inline")
    }
    fn retain_node_input(&mut self, _: &NodeKey) -> Result<(), ReservationDenied> {
        panic!("Text has no native node")
    }
    fn retain_effective_input(&mut self, _: &EffectiveId) -> Result<(), ReservationDenied> {
        panic!("Text has no effective identity")
    }
    fn retain_unit_input(&mut self, _: &UnitId) -> Result<(), ReservationDenied> {
        panic!("Text has no unit")
    }
    fn permit_allocation(&mut self, requested: usize) -> Result<(), ReservationDenied> {
        self.physical_requests += 1;
        self.physical_bytes += requested;
        if self.stopped.is_some() {
            return Err(ReservationDenied);
        }
        if self.cancel_at_permission {
            self.cancel_at_permission = false;
            self.owner.cancel(CancelCause::Requested);
        }
        // SAME actual owner check as ConstructionAdmission, no byte debit.
        // All invocation/meter setup and teardown completes BEFORE arming.
        let admitted = self.finish(
            self.owner
                .charge(Charge::new(ChargePoint::GraphEdge).work(Integer::zero())),
        );
        if admitted.is_ok() && (self.fail_physical || self.arm_after_permission == Some(requested))
        {
            self.arm_after_permission = None;
            fsv_failing_allocator::arm(0);
        }
        admitted
    }
    fn construct_node_input(
        &mut self,
        _: &mut dyn FnMut(
            &mut dyn FnMut(usize) -> Result<(), ReservationDenied>,
        ) -> Result<NodeKey, NodeKeyConstructionError<ReservationDenied>>,
    ) -> Result<NodeKey, NodeKeyConstructionError<ReservationDenied>> {
        panic!("Text clone constructs no node")
    }
}
impl DiagnosticValueAdmission for CopyAdmission<'_> {
    fn preserve_environment_failure(
        &mut self,
        _: filament_semantic_value::declaration::EnvironmentFailure,
    ) -> crate::simulation::model::ModelKeyExpansionError {
        panic!("this scalar fixture invokes no environment query")
    }

    fn retain_state_inputs(
        &mut self,
        _original: &fsl_semantics::model::state::ModelState,
    ) -> Result<(), crate::simulation::model::ModelKeyExpansionError> {
        panic!("this scalar fixture invokes no state/type constructor")
    }
    fn retain_state_population_input(
        &mut self,
        _original: &std::sync::Arc<fsl_semantics::model::state::StateObjects>,
    ) -> Result<(), crate::simulation::model::ModelKeyExpansionError> {
        panic!("this scalar fixture invokes no state/type constructor")
    }
    fn retain_state_object_input(
        &mut self,
        _original: &std::sync::Arc<fsl_semantics::model::state::StateObject>,
    ) -> Result<(), crate::simulation::model::ModelKeyExpansionError> {
        panic!("this scalar fixture invokes no state/type constructor")
    }
    fn retain_state_object_key_input(
        &mut self,
        _original: &std::sync::Arc<str>,
    ) -> Result<(), crate::simulation::model::ModelKeyExpansionError> {
        panic!("this scalar fixture invokes no state/type constructor")
    }
    fn adopt_constructed_state(
        &mut self,
        _original: &fsl_semantics::model::state::ModelState,
        _constructed: &fsl_semantics::model::state::ModelState,
    ) -> Result<(), crate::simulation::model::ModelKeyExpansionError> {
        panic!("this scalar fixture invokes no state/type constructor")
    }
    fn construct_type_arc(
        &mut self,
        _build: &mut dyn FnMut(
            &mut dyn fsl_foundation::budget::DiagnosticPreparationBudget,
        ) -> Result<
            std::sync::Arc<filament_exact::ValueType>,
            crate::simulation::model::ModelKeyExpansionError,
        >,
    ) -> Result<
        std::sync::Arc<filament_exact::ValueType>,
        crate::simulation::model::ModelKeyExpansionError,
    > {
        panic!("this scalar fixture invokes no state/type constructor")
    }

    fn retain_state_origin_inputs(
        &mut self,
        _indices: &fsl_semantics::model::object_environment::ReferenceOriginIndices,
        _writes: Option<
            &std::sync::Arc<fsl_semantics::model::object_environment::ReferenceOriginWrites>,
        >,
    ) -> Result<(), crate::simulation::model::ModelKeyExpansionError> {
        panic!("this scalar fixture invokes no state-origin construction")
    }
    fn validate_origin_environment(
        &mut self,
        _environment: &fsl_semantics::model::object_environment::ObjectEnvironment,
    ) -> Result<(), filament_exact::ReservationDenied> {
        panic!("this scalar fixture invokes no state-origin construction")
    }
    fn construct_origin_delta(
        &mut self,
        _original: &fsl_semantics::model::object_environment::ReferenceOriginIndices,
        _rows: Vec<(
            filament_exact::NodeKey,
            String,
            filament_semantic_value::declaration::FieldRef,
            fsl_semantics::model::object_environment::ReferenceOrigins,
        )>,
    ) -> Result<
        fsl_semantics::model::object_environment::ReferenceOriginIndices,
        filament_exact::ReservationDenied,
    > {
        panic!("this scalar fixture invokes no state-origin construction")
    }
    fn construct_state_origin_writes(
        &mut self,
        _original: Option<
            &std::sync::Arc<fsl_semantics::model::object_environment::ReferenceOriginWrites>,
        >,
        _build: &mut dyn FnMut(
            &mut dyn fsl_foundation::budget::DiagnosticPreparationBudget,
        ) -> Result<
            std::sync::Arc<fsl_semantics::model::object_environment::ReferenceOriginWrites>,
            crate::simulation::model::ModelKeyExpansionError,
        >,
    ) -> Result<
        std::sync::Arc<fsl_semantics::model::object_environment::ReferenceOriginWrites>,
        crate::simulation::model::ModelKeyExpansionError,
    > {
        panic!("this scalar fixture invokes no state-origin construction")
    }

    fn preserve_observation_failure(
        &mut self,
        _: fsl_semantics::model::observation::ObservationPreparationError,
    ) -> ModelKeyExpansionError {
        panic!("this copy fixture performs no observation preparation")
    }
    fn preserve_clock_identity_failure(
        &mut self,
        _: fsl_semantics::model::clock_reference::identity::IdentityError<
            core::convert::Infallible,
        >,
    ) -> ModelKeyExpansionError {
        panic!("these scalar fixtures invoke no Clock codec")
    }
    fn preserve_identity_copy_failure(
        &mut self,
        _: filament_exact::IdentityCopyError<core::convert::Infallible>,
    ) -> ModelKeyExpansionError {
        panic!("these scalar fixtures copy no Clock")
    }
    fn preserve_noncanonical_integer(
        &mut self,
        _: filament_exact::NonCanonicalInteger,
    ) -> ModelKeyExpansionError {
        panic!("Text clone fixture performs no native integer parse")
    }
    fn preserve_integer_decimal_failure(
        &mut self,
        _: filament_exact::IntegerDecimalError,
    ) -> ModelKeyExpansionError {
        panic!("Text clone fixture performs no native integer decimal rendering")
    }
    fn preserve_universe_identity_failure(
        &mut self,
        _: fsl_semantics::model::normalize::UniverseIdentityError,
    ) -> ModelKeyExpansionError {
        panic!("Text clone fixture performs no universe normalization")
    }
    fn preserve_empty_object_identity(
        &mut self,
        _: filament_exact::EmptyObjectIdentity,
    ) -> ModelKeyExpansionError {
        panic!("Text clone fixture constructs no object identity")
    }
    fn nodes_equal(&mut self, _: &NodeKey, _: &NodeKey) -> Result<bool, ModelKeyExpansionError> {
        panic!("Text clone compares no nodes")
    }
    fn construct_node(
        &mut self,
        _: &mut DiagnosticNodeBuild<'_>,
    ) -> Result<NodeKey, ModelKeyExpansionError> {
        panic!("Text clone constructs no node")
    }
    fn borrowed_value(&mut self, _: &Value) -> Result<(), ModelKeyExpansionError> {
        panic!("Text owns inline string buffers, no shared Value backing")
    }
    fn borrowed_type(&mut self, _: &ValueType) -> Result<(), ModelKeyExpansionError> {
        panic!("Text's type is inline")
    }
    fn borrowed_node(&mut self, _: &NodeKey) -> Result<(), ModelKeyExpansionError> {
        panic!("Text has no native node")
    }
}

#[trace("FR-226-AC-13")]
#[test]
fn copied_text_admits_original_owned_storage_for_legacy_and_reserved_values() {
    for profile in [
        TextProfile::BinaryUtf8,
        TextProfile::UnicodeScalars,
        TextProfile::Nfc,
    ] {
        for reserved in [false, true] {
            let original = Value::Text(native_text(profile, reserved));
            let Value::Text(text) = &original else {
                panic!("native fixture")
            };
            let expected = owned_text_bytes(text);
            let cancel = Cancel::new();
            let owner = DiagnosticBudget::new(expected, LIMITS, &cancel);
            let mut budget = CopyAdmission {
                owner: &owner,
                stopped: None,
                arm_after_permission: None,
                cancel_at_permission: false,
                physical_requests: 0,
                physical_bytes: 0,
                fail_physical: false,
            };
            let copied = owner.with_invocation_meter(|meter| {
                let mut values = Values {
                    meter,
                    budget: &mut budget,
                    record: &|_| panic!("native copy invokes no scalar evaluator"),
                    stopped: None,
                };
                let value = values.copied_value(&original);
                assert!(values.stopped.is_none());
                value.expect("exact owned native lengths fit before the real Clone")
            });
            assert!(budget.stopped.is_none());
            assert_eq!(owner.usage().retained_bytes, expected);
            assert_eq!(owner.usage().work_units, 3 + expected);
            let Value::Text(copied) = copied else {
                panic!("same native type")
            };
            assert_eq!(copied.text_type(), text.text_type());
            assert_eq!(copied.payload(), text.payload());
            assert_eq!(copied.retained_storage(), text.retained_storage());
            assert_eq!(copied.retained(), text.retained());
        }
    }
}

#[trace("FR-226-AC-13")]
#[test]
fn copied_text_denial_precedes_clone_and_keeps_original_owner_cause() {
    for profile in [TextProfile::UnicodeScalars, TextProfile::Nfc] {
        for reserved in [false, true] {
            let original = Value::Text(native_text(profile, reserved));
            let Value::Text(text) = &original else {
                panic!("native fixture")
            };
            let expected = owned_text_bytes(text);
            let cancel = Cancel::new();
            let owner = DiagnosticBudget::new(expected - 1, LIMITS, &cancel);
            let mut budget = CopyAdmission {
                owner: &owner,
                stopped: None,
                arm_after_permission: None,
                cancel_at_permission: false,
                physical_requests: 0,
                physical_bytes: 0,
                fail_physical: false,
            };
            owner.with_invocation_meter(|meter| {
                let mut values = Values {
                    meter,
                    budget: &mut budget,
                    record: &|_| panic!("copy invokes no scalar evaluator"),
                    stopped: None,
                };
                assert!(values.copied_value(&original).is_none());
                assert!(matches!(
                    values.stopped,
                    Some(ModelKeyExpansionError::Key(ModelKeyError::Denied))
                ));
            });
            assert!(matches!(budget.stopped, Some(BudgetStop::Limit(stop))
                if stop == LimitExceeded::new(Setting::AnalysisRetainedBytes, expected - 1, u128::from(expected))));
            assert_eq!(text.payload().as_str(), "e\u{301}");
            assert_eq!(
                text.retained(),
                if profile == TextProfile::Nfc {
                    "é"
                } else {
                    "e\u{301}"
                }
            );
        }
    }
}

struct FactoryRun {
    value: Option<Value>,
    stopped: Option<ModelKeyExpansionError>,
    original: Option<BudgetStop>,
    scalar: Option<fsl_foundation::budget::DiagnosticStop>,
    retained: u64,
    admission_count: u64,
    charge_points: Vec<ChargePoint>,
    physical_requests: usize,
    physical_bytes: usize,
}

fn construct_text(
    input: &str,
    kind: &TextType,
    bound: u64,
    limits: ScalarLimits,
    cancelled: bool,
    fail_physical: bool,
) -> FactoryRun {
    use std::cell::RefCell;
    let cancel = Cancel::new();
    if cancelled {
        cancel.cancel(filament_exact::CancelCause::Requested);
    }
    let owner = DiagnosticBudget::new(bound, limits, &cancel);
    let mut budget = CopyAdmission {
        owner: &owner,
        stopped: None,
        arm_after_permission: None,
        physical_requests: 0,
        physical_bytes: 0,
        fail_physical,
        cancel_at_permission: false,
    };
    let scalar = RefCell::new(None);
    let (value, stopped, admission_count, charge_points) = owner.with_invocation_meter(|meter| {
        let record = |cause| {
            *scalar.borrow_mut() = Some(cause);
        };
        let mut values = Values {
            meter,
            budget: &mut budget,
            record: &record,
            stopped: None,
        };
        let value = values.admitted_text(kind, input);
        let stopped = values.stopped.take();
        drop(values);
        (
            value,
            stopped,
            meter.admission_count(),
            meter
                .admitted_charges()
                .iter()
                .map(|record| record.point)
                .collect(),
        )
    });
    FactoryRun {
        value,
        stopped,
        original: budget.stopped,
        scalar: scalar.into_inner(),
        retained: owner.usage().retained_bytes,
        admission_count,
        charge_points,
        physical_requests: budget.physical_requests,
        physical_bytes: budget.physical_bytes,
    }
}

// Native test-support records are retained data too. Keep their proof separate
// from the tiny payload lengths; none of these payload fields has record size.
fn metadata_bytes(points: &[ChargePoint]) -> u64 {
    u64::try_from(points.len() * std::mem::size_of::<filament_exact::AdmittedCharge>())
        .expect("finite native charge records")
}

fn metadata_capacity_bytes(points: &[ChargePoint]) -> u64 {
    // Native Funding::push grows the admitted-record Vec to four, then eight
    // records. These fixtures admit at most six; capacity is never logical debit.
    assert!(points.len() <= 6);
    let capacity_requests = match points.len() {
        0 => 0,
        1..=4 => 4,
        _ => 4 + 8,
    };
    capacity_requests * std::mem::size_of::<filament_exact::AdmittedCharge>() as u64
}

fn assert_text_storage(run: &FactoryRun, points: &[ChargePoint], payload_bytes: u64) {
    assert_eq!(run.charge_points, points);
    assert_eq!(run.admission_count, points.len() as u64);
    assert_eq!(run.retained, metadata_bytes(points) + payload_bytes);
}

fn text_charge_points(profile: TextProfile, normalized: Option<&str>) -> Vec<ChargePoint> {
    let mut points = vec![ChargePoint::TextInputBytes, ChargePoint::TextDecodeScalars];
    if let Some(text) = normalized {
        assert!(matches!(profile, TextProfile::Nfd | TextProfile::Nfc));
        points.push(ChargePoint::TextNormalizeInput);
        points.extend(text.chars().map(|_| ChargePoint::TextNormalizeOutput));
    }
    points.push(ChargePoint::TextResultRetain);
    points
}

#[trace("FR-226-AC-13", "FR-226-AC-16")]
#[test]
fn native_text_factory_counts_actual_initialized_fields_not_capacity_or_moved_input() {
    for (input, profile, expected_retained, expected_bytes) in [
        ("é", TextProfile::BinaryUtf8, None, 2),
        ("é", TextProfile::UnicodeScalars, None, 2),
        ("é", TextProfile::Nfd, Some("e\u{301}"), 5),
        ("e\u{301}", TextProfile::Nfc, Some("é"), 5),
    ] {
        let kind = TextType::new(0, 100, profile).expect("native bounds");
        let points = text_charge_points(profile, expected_retained);
        let grant = metadata_bytes(&points) + expected_bytes;
        let result = construct_text(input, &kind, grant, LIMITS, false, false);
        assert_text_storage(&result, &points, expected_bytes);
        let Some(Value::Text(text)) = result.value else {
            panic!("original native Text result")
        };
        assert!(result.stopped.is_none());
        assert!(result.original.is_none());
        assert!(result.scalar.is_none());
        assert!(result.physical_requests > 0);
        assert_eq!(result.retained - metadata_bytes(&points), expected_bytes);
        assert_eq!(text.text_type(), &kind);
        assert_eq!(text.payload().as_str(), input);
        assert_eq!(text.payload().provenance(), &TextProvenance::Runtime);
        assert_eq!(text.retained_storage(), expected_retained);
        if profile == TextProfile::Nfd {
            assert!(
                u64::try_from(result.physical_bytes).expect("finite native growth")
                    - metadata_capacity_bytes(&points)
                    > result.retained - metadata_bytes(&points),
                "native growth includes old prefix capacity but initialized logical lengths do not"
            );
        }
    }
}

#[trace("FR-226-AC-13", "FR-226-AC-16")]
#[test]
fn native_text_factory_keeps_first_owner_denial_and_original_scalar_outcomes() {
    use fsl_foundation::budget::DiagnosticStop;
    let kind = TextType::new(0, 100, TextProfile::Nfd).expect("native bounds");
    let points = text_charge_points(TextProfile::Nfd, Some("e\u{301}"));
    // The second normalized scalar is charged before its two-byte payload
    // initialization. Capacity for that append must not follow the denial.
    let prefix = &points[..points.len() - 1];
    let denial_bound = metadata_bytes(prefix) + 4;
    let denied = construct_text("é", &kind, denial_bound, LIMITS, false, false);
    assert!(denied.value.is_none());
    assert!(matches!(
        denied.stopped,
        Some(ModelKeyExpansionError::Key(ModelKeyError::Denied))
    ));
    assert_eq!(
        denied.original,
        Some(BudgetStop::Limit(LimitExceeded::new(
            Setting::AnalysisRetainedBytes,
            denial_bound,
            u128::from(metadata_bytes(prefix) + 5)
        )))
    );
    assert_text_storage(&denied, prefix, 3);
    assert_eq!(denied.physical_requests, 4);
    assert_eq!(
        denied.physical_bytes as u64,
        metadata_capacity_bytes(prefix) + 3
    );
    assert!(
        denied.scalar.is_none(),
        "storage denial is not a scalar accounting record"
    );

    let mut limits = LIMITS;
    limits.text_scalars = 0;
    let accounting_points = [ChargePoint::TextInputBytes];
    let accounting_grant = metadata_bytes(&accounting_points) + 2;
    let accounting = construct_text("é", &kind, accounting_grant, limits, false, false);
    assert!(accounting.value.is_none());
    assert!(accounting.original.is_none());
    assert_text_storage(&accounting, &accounting_points, 2);
    assert!(matches!(accounting.scalar,
        Some(DiagnosticStop::KernelAccounting { record, configured_limit: 0 })
        if record.limit_kind == filament_exact::LimitKind::TextScalars
            && record.charge_point == ChargePoint::TextDecodeScalars));

    let refused_kind = TextType::new(0, 0, TextProfile::Nfd).expect("native empty-length bound");
    let refused_grant = metadata_bytes(prefix) + 5;
    let refused = construct_text("é", &refused_kind, refused_grant, LIMITS, false, false);
    assert_text_storage(&refused, prefix, 5);
    assert!(refused.value.is_none());
    assert!(refused.original.is_none());
    assert!(matches!(refused.scalar,
        Some(DiagnosticStop::KernelRefused(filament_exact::Refusal::TextLengthOutOfDomain { target }))
        if target == refused_kind));

    let cancelled = construct_text("é", &kind, 0, LIMITS, true, false);
    assert!(cancelled.value.is_none());
    assert_eq!(cancelled.retained, 0);
    assert_eq!(
        cancelled.original,
        Some(BudgetStop::Cancelled(
            filament_exact::CancelCause::Requested
        ))
    );
    assert!(cancelled.scalar.is_none());
}

#[trace("FR-226-AC-13", "FR-226-AC-16")]
#[test]
fn native_text_factory_preserves_actual_allocator_request_before_initialization() {
    let kind = TextType::new(0, 100, TextProfile::UnicodeScalars).expect("native bounds");
    let failed = construct_text("é", &kind, 2, LIMITS, false, true);
    let requested =
        fsv_failing_allocator::disarm().expect("the real original SDK String allocation failed");
    assert_eq!(requested, 2);
    assert!(failed.value.is_none());
    assert!(matches!(failed.stopped,
        Some(ModelKeyExpansionError::Key(ModelKeyError::Encoding(
            crate::simulation::EncodingRefusal::Allocation { requested: original })))
        if original == requested));
    assert!(failed.original.is_none());
    assert!(failed.scalar.is_none());
    assert_text_storage(&failed, &[], 2);
    assert_eq!(failed.physical_requests, 1);
    assert_eq!(failed.physical_bytes, 2);
    // Retain precedes physical capacity: the admitted payload debit survives
    // allocation failure, while no native meter record has yet been admitted.
    let points = text_charge_points(TextProfile::UnicodeScalars, None);
    let retry = construct_text(
        "é",
        &kind,
        metadata_bytes(&points) + 2,
        LIMITS,
        false,
        false,
    );
    assert!(matches!(retry.value, Some(Value::Text(_))));
    assert_text_storage(&retry, &points, 2);
}
