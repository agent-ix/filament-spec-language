// SPDX-License-Identifier: AGPL-3.0-or-later
//! Original history admission retains actual native encoder failures before
//! a later cancellation, through the same real writer and owner.

use filament_exact::{
    Cancel, CancelCause, Integer, IntegerDecimalBudget, Reservation, ReservationDenied,
    ScalarLimits,
};
use filament_semantic_value::identity_limits::IdentityLimits;
use fsl_foundation::budget::{BudgetStop, DiagnosticBudget};
use fsl_foundation::Setting;
use ix_trace_rs::trace;

use super::{Admission, ModelKeyBudget, ModelKeyError, ProjectionStop};
use crate::simulation::model::encode::bounded;
use fsl_foundation::diagnostic::EncodingRefusal;

const LIMITS: ScalarLimits = ScalarLimits {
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
const IDENTITY: IdentityLimits = IdentityLimits {
    input_bytes: 100_000,
};

// REAL Admission makes every owner decision. The decorator arms the existing
// allocator only after its actual permission. Cancellation is triggered only
// after that original native stop has entered the real owner's first slot.
struct FailPhysical<'borrow, 'owner> {
    actual: &'borrow mut Admission<'owner>,
    cancel: &'borrow Cancel,
    cancel_after_failure: bool,
}
impl Reservation for FailPhysical<'_, '_> {
    fn reserve(&mut self, bytes: usize) -> Result<(), ReservationDenied> {
        self.actual.reserve(bytes)
    }
}
impl IntegerDecimalBudget for FailPhysical<'_, '_> {
    fn work(&mut self, units: u64) -> Result<(), ReservationDenied> {
        self.actual.work(units)
    }
}
impl ModelKeyBudget for FailPhysical<'_, '_> {
    fn permit_key_allocation(&mut self, requested: usize) -> Result<(), ReservationDenied> {
        self.actual.permit_key_allocation(requested)?;
        fsv_failing_allocator::arm(0);
        Ok(())
    }
    fn initialize_key_storage(&mut self, bytes: usize) -> Result<(), ReservationDenied> {
        self.actual.initialize_key_storage(bytes)
    }
    fn preserve_key_failure(&mut self, original: ModelKeyError) -> ModelKeyError {
        let marker = self.actual.preserve_key_failure(original);
        if self.cancel_after_failure {
            self.cancel.cancel(CancelCause::Requested);
        }
        marker
    }
    fn integer(&mut self, value: &Integer) -> Result<(), ReservationDenied> {
        self.actual.integer(value)
    }
}

#[trace("FR-226-AC-13", "FR-226-AC-16")]
#[test]
fn original_history_admission_retains_native_allocation_before_late_cancellation() {
    for cancel_after_failure in [false, true] {
        let document = filament_canonical::read(b"true", 4).expect("native finite input document");
        let request = Cancel::new();
        let _counting = request.count_charges();
        let owner = DiagnosticBudget::new(100_000, LIMITS, &request);
        let cancel = owner.cancellation_token();
        let mut actual = Admission::new(&owner);
        let encoded = bounded::node_bytes(
            document.root(),
            IDENTITY,
            &mut FailPhysical {
                actual: &mut actual,
                cancel: &cancel,
                cancel_after_failure,
            },
            &cancel,
        );
        let requested =
            fsv_failing_allocator::disarm().expect("original native encoder allocation failed");
        let settled = actual.finish(encoded);
        assert!(matches!(settled,
            Err(ProjectionStop::Native(ModelKeyError::Encoding(EncodingRefusal::Allocation { requested: original })))
            if original == requested));
        assert_eq!(request.charges(), 0);
        if cancel_after_failure {
            assert_eq!(cancel.cause(), Some(CancelCause::Requested));
        } else {
            assert_eq!(cancel.cause(), None);
        }
    }
}

#[trace("FR-226-AC-13")]
#[test]
fn original_history_admission_uses_logical_output_length_and_exact_owner_bound() {
    let document = filament_canonical::read(b"true", 4).expect("native finite input document");
    for bound in [0, 3, 4, 5] {
        let request = Cancel::new();
        let owner = DiagnosticBudget::new(bound, LIMITS, &request);
        let cancel = owner.cancellation_token();
        let mut actual = Admission::new(&owner);
        let encoded = bounded::node_bytes(document.root(), IDENTITY, &mut actual, &cancel);
        let settled = actual.finish(encoded);
        if bound < 4 {
            assert!(matches!(settled,
                Err(ProjectionStop::Owned(BudgetStop::Limit(stop)))
                if stop.setting() == Setting::AnalysisRetainedBytes && stop.configured_bound() == bound));
        } else {
            assert_eq!(settled.expect("actual initialized output fits"), b"true");
            assert_eq!(owner.usage().retained_bytes, 4);
        }
    }
}
