// SPDX-License-Identifier: AGPL-3.0-or-later
//! Actual canonical setup slot reservation and original native error custody.

use filament_exact::{Cancel, CancelCause};
use fsl_foundation::budget::{BudgetStop, DiagnosticBudget};
use ix_trace_rs::trace;

use super::super::admission::ProjectionStop;
use super::field_setup_slot;

#[trace("FR-226-AC-13", "FR-226-AC-16")]
#[test]
fn setup_slot_preserves_actual_additional_element_argument_and_native_error_before_late_cancel() {
    for cancel_after in [false, true] {
        let probe_request = Cancel::new();
        let probe_owner = DiagnosticBudget::new(
            100_000,
            super::super::source_tests::LIMITS,
            &probe_request,
        );
        let mut probe_slots = Vec::<u64>::new();
        fsv_failing_allocator::begin_counting();
        field_setup_slot(&probe_owner, &mut probe_slots)
            .expect("the probe setup admits its actual Vec reservation");
        let allocations = fsv_failing_allocator::end_counting();
        assert!(allocations > 0, "the probe includes a physical Vec request");

        let request = Cancel::new();
        let _polls = request.count_charges();
        let owner = DiagnosticBudget::new(100_000, super::super::source_tests::LIMITS, &request);
        let mut slots = Vec::<u64>::new();
        // All actual input owners are ready. The original helper's Work and
        // initialized-slot decisions precede its SAME native Vec reservation.
        // Deny the last request from an equivalent successful setup pass; the
        // Vec reservation is the final allocation in field_setup_slot.
        fsv_failing_allocator::arm(allocations - 1);
        let result = field_setup_slot(&owner, &mut slots);
        let failed = fsv_failing_allocator::disarm();
        assert_eq!(
            failed,
            Some(std::mem::size_of::<u64>()),
            "actual first physical Vec request"
        );
        let Err(ProjectionStop::VecReservation {
            additional,
            original,
        }) = result
        else {
            panic!("retain the actual native reserve failure and its original argument")
        };
        assert_eq!(additional, 1);
        assert!(slots.is_empty());
        assert_eq!(slots.capacity(), 0);
        assert_eq!(
            owner.usage().retained_bytes,
            u64::try_from(std::mem::size_of::<u64>()).unwrap(),
            "the granted initialized slot is retained after physical failure"
        );
        if cancel_after {
            owner.cancel(CancelCause::Requested);
        }
        // Move the genuine std error after cancellation, without classifying
        // it as Allocation/Capacity or substituting the later cancel record.
        let moved = ProjectionStop::VecReservation {
            additional,
            original,
        };
        assert!(matches!(
            moved,
            ProjectionStop::VecReservation { additional: 1, .. }
        ));
        assert_eq!(request.charges(), 0);
        assert_eq!(request.tripped(), None);
    }
}

#[trace("FR-226-AC-13", "FR-226-AC-16")]
#[test]
fn setup_slot_owner_denial_precedes_growth_and_spare_capacity_still_owes_only_new_length() {
    let request = Cancel::new();
    let _polls = request.count_charges();
    let owner = DiagnosticBudget::new(0, super::super::source_tests::LIMITS, &request);
    let mut empty = Vec::<u64>::new();
    assert!(matches!(
        field_setup_slot(&owner, &mut empty),
        Err(ProjectionStop::Owned(BudgetStop::Limit(_)))
    ));
    assert_eq!(empty.capacity(), 0);
    assert_eq!(owner.usage().retained_bytes, 0);
    let owner = DiagnosticBudget::new(100_000, super::super::source_tests::LIMITS, &request);
    let mut spare = Vec::<u64>::with_capacity(2);
    let capacity = spare.capacity();
    field_setup_slot(&owner, &mut spare).expect("ready slot with actual spare capacity");
    spare.push(7);
    assert_eq!(spare.capacity(), capacity);
    assert_eq!(
        owner.usage().retained_bytes,
        u64::try_from(std::mem::size_of::<u64>()).unwrap()
    );
    assert_eq!(request.charges(), 0);
    assert_eq!(request.tripped(), None);
}
