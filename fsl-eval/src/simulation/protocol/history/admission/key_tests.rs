// SPDX-License-Identifier: AGPL-3.0-or-later
//! Original history admission retains actual native encoder failures before
//! a later cancellation, through the same real writer and owner.

use filament_exact::{Cancel, CancelCause, PhysicalStop, Stop, ValueLimits};
use filament_semantic_value::identity_limits::IdentityLimits;
use fsl_foundation::budget::{BudgetStop, DiagnosticBudget};
use ix_trace_rs::trace;

use super::{Admission, ModelKeyError, ProjectionStop};
use crate::simulation::model::encode::bounded;
use fsl_foundation::diagnostic::EncodingRefusal;

const LIMITS: ValueLimits = ValueLimits {
    integer_bits: 100_000,
    decimal_digits: 100_000,
    scale_expansion: 100_000,
    text_input_bytes: 100_000,
    text_scalars: 100_000,
    normalized_scalars: 100_000,
    unit_edges: 100_000,
    value_occurrences: 100_000,
};
const IDENTITY: IdentityLimits = IdentityLimits {
    input_bytes: 100_000,
};

/// The encoder's own allocation failure is the owner's first stop; a later
/// cancellation of the same owner does not replace it.
#[trace("FR-226-AC-13", "FR-226-AC-16")]
#[test]
fn original_history_admission_retains_native_allocation_before_late_cancellation() {
    for cancel_after_failure in [false, true] {
        let document = filament_canonical::read(b"true", 4).expect("native finite input document");
        let request = Cancel::new();
        let owner = DiagnosticBudget::new(100_000, LIMITS, &request);
        let cancel = owner.cancellation_token();
        let mut actual = Admission::new(&owner);
        let context = actual.context();
        fsv_failing_allocator::arm(0);
        let encoded = bounded::node_bytes(document.root(), IDENTITY, &context);
        let requested =
            fsv_failing_allocator::disarm().expect("original native encoder allocation failed");
        if cancel_after_failure {
            cancel.cancel(CancelCause::Requested);
        }
        let settled = actual.finish(encoded);
        assert!(matches!(settled,
            Err(ProjectionStop::Native(ModelKeyError::Encoding(EncodingRefusal::Allocation { requested: original })))
            if original == requested));
        assert_eq!(request.tripped(), None);
        if cancel_after_failure {
            assert_eq!(cancel.cause(), Some(CancelCause::Requested));
        } else {
            assert_eq!(cancel.cause(), None);
        }
    }
}

/// The owner's retained grant bounds the encoder's output: one byte below the
/// output length refuses with the kernel's workspace stop, the length admits.
#[trace("FR-226-AC-13")]
#[test]
fn original_history_admission_uses_logical_output_length_and_exact_owner_bound() {
    let document = filament_canonical::read(b"true", 4).expect("native finite input document");
    for bound in [0, 3, 4, 5] {
        let request = Cancel::new();
        let owner = DiagnosticBudget::new(bound, LIMITS, &request);
        let mut actual = Admission::new(&owner);
        let encoded = bounded::node_bytes(document.root(), IDENTITY, &actual.context());
        let settled = actual.finish(encoded);
        if bound < 4 {
            assert!(
                matches!(settled,
                Err(ProjectionStop::Owned(BudgetStop::Kernel(Stop::Physical(
                    PhysicalStop::WorkspaceLimit { bound: limit, .. }
                )))) if limit == bound),
                "{bound}: {settled:?}"
            );
        } else {
            assert_eq!(settled.expect("actual initialized output fits"), b"true");
        }
    }
}
