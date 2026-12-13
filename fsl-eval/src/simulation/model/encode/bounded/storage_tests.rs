// SPDX-License-Identifier: AGPL-3.0-or-later
//! The original native Scope's logical lengths and physical permission.
//!
//! Component controls only: private writer/reader initialized metadata and
//! private native work remain separate original-owner qualification gaps.

use std::sync::atomic::{AtomicUsize, Ordering};
use std::sync::Arc;

use filament_exact::{Charge, ChargePoint, ScalarLimits};
use fsl_foundation::budget::{BudgetStop, DiagnosticBudget};
use fsl_foundation::diagnostic::LimitExceeded;
use ix_trace_rs::trace;

use super::*;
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

// The real diagnostic owner is lent to native Scope. The test decorator
// observes physical requests without replacing the allocator or writer.
struct Logical<'owner> {
    owner: &'owner DiagnosticBudget,
    first: Option<BudgetStop>,
    requests: Vec<usize>,
    initializations: usize,
    fail_allocation: bool,
}
impl<'owner> Logical<'owner> {
    fn new(owner: &'owner DiagnosticBudget) -> Self {
        Self {
            owner,
            first: None,
            requests: Vec::new(),
            initializations: 0,
            fail_allocation: false,
        }
    }
    fn finish(&mut self, result: Result<(), BudgetStop>) -> Result<(), ReservationDenied> {
        result.map_err(|original| {
            if self.first.is_none() {
                self.first = Some(original);
            }
            ReservationDenied
        })
    }
}
impl Reservation for Logical<'_> {
    fn reserve(&mut self, bytes: usize) -> Result<(), ReservationDenied> {
        self.finish(
            self.owner
                .retain(u64::try_from(bytes).expect("finite fixture")),
        )
    }
}
impl IntegerDecimalBudget for Logical<'_> {
    fn work(&mut self, units: u64) -> Result<(), ReservationDenied> {
        self.finish(
            self.owner
                .charge(Charge::new(ChargePoint::GraphEdge).work(Integer::from(units))),
        )
    }
}
impl ModelKeyBudget for Logical<'_> {
    fn permit_key_allocation(&mut self, requested: usize) -> Result<(), ReservationDenied> {
        if self.first.is_some() {
            return Err(ReservationDenied);
        }
        self.finish(
            self.owner
                .charge(Charge::new(ChargePoint::GraphEdge).work(Integer::zero())),
        )?;
        self.requests.push(requested);
        if self.fail_allocation {
            fsv_failing_allocator::arm(0);
        }
        Ok(())
    }
    fn initialize_key_storage(
        &mut self,
        initialized_bytes: usize,
    ) -> Result<(), ReservationDenied> {
        self.initializations += 1;
        Reservation::reserve(self, initialized_bytes)
    }
    fn integer(&mut self, value: &Integer) -> Result<(), ReservationDenied> {
        self.finish(
            self.owner
                .charge(Charge::new(ChargePoint::GraphResultRetain).size(
                    filament_exact::LimitKind::IntegerBits,
                    value.magnitude_bits(),
                )),
        )
    }
}

fn scope<'scope>(budget: &'scope mut dyn ModelKeyBudget, cancel: &'scope Cancel) -> Scope<'scope> {
    Scope::admitted(IDENTITY, AdmittedBudget::Existing(budget), cancel)
}

#[trace("FR-226-AC-13")]
#[test]
fn logical_scope_output_counts_new_bytes_across_reallocation_spare_capacity_and_move() {
    let request = Cancel::new();
    let owner = DiagnosticBudget::new(8, LIMITS, &request);
    let cancel = owner.cancellation_token();
    let mut admission = Logical::new(&owner);
    let mut output = Vec::new();
    {
        let scope = scope(&mut admission, &cancel);
        for byte in [b"a", b"b", b"c", b"d"] {
            scope.append(&mut output, byte).expect("new byte fits");
        }
        assert_eq!(owner.usage().retained_bytes, 4);
    }
    assert_eq!(output, b"abcd");
    assert_eq!(
        admission.requests,
        [1, 2, 4],
        "physical growth preserves original doubling recipe"
    );
    let before_move = owner.usage();
    let text = String::from_utf8(output).expect("original UTF8 bytes move");
    assert_eq!(
        owner.usage(),
        before_move,
        "moving initialized data creates no second payload"
    );
    let mut copied = Vec::new();
    scope(&mut admission, &cancel)
        .append(&mut copied, text.as_bytes())
        .expect("distinct copy fits");
    assert_eq!(copied, text.as_bytes());
    assert_eq!(
        owner.usage().retained_bytes,
        8,
        "an actual second owned byte buffer is paid"
    );
}

#[trace("FR-226-AC-13")]
#[test]
fn logical_scope_native_output_obeys_zero_and_exact_length_neighbors() {
    // Native quire escaping makes this original string exactly four UTF8 bytes
    // including quotes. Its own hidden writer metadata is not qualified here.
    for bound in [0, 3, 4, 5] {
        let request = Cancel::new();
        let owner = DiagnosticBudget::new(bound, LIMITS, &request);
        let cancel = owner.cancellation_token();
        let mut admission = Logical::new(&owner);
        let result = scope(&mut admission, &cancel).canonical(|writer| writer.string("é"));
        if bound < 4 {
            assert_eq!(result, Err(ModelKeyError::Denied));
            assert!(matches!(admission.first,
                Some(BudgetStop::Limit(stop)) if stop.setting() == Setting::AnalysisRetainedBytes
                    && stop.configured_bound() == bound && stop.actual() > u128::from(bound)));
            assert!(owner.usage().retained_bytes <= bound);
        } else {
            assert_eq!(
                result.expect("exact initialized output length fits"),
                "\"é\"".as_bytes()
            );
            assert!(admission.first.is_none());
            assert_eq!(owner.usage().retained_bytes, 4);
        }
    }
}

#[trace("FR-226-AC-13")]
#[test]
fn logical_scope_new_slots_are_paid_even_when_an_old_slot_is_reused() {
    let request = Cancel::new();
    let owner = DiagnosticBudget::new(24, LIMITS, &request);
    let cancel = owner.cancellation_token();
    let mut admission = Logical::new(&owner);
    let mut entries = Vec::<u64>::new();
    {
        let scope = scope(&mut admission, &cancel);
        scope
            .reserve(&mut entries, 2)
            .expect("two actual pending entries");
        entries.extend([7, 11]);
        entries.pop();
        scope
            .reserve(&mut entries, 1)
            .expect("one new entry uses spare capacity");
        entries.push(13);
        scope
            .reserve(&mut entries, 0)
            .expect("zero data owns no new bytes");
    }
    assert_eq!(entries, [7, 13]);
    assert_eq!(
        admission.requests,
        [16],
        "no physical reallocation for the reused slot"
    );
    assert_eq!(
        owner.usage().retained_bytes,
        24,
        "dropping entries does not refund cumulative admission"
    );
}

#[trace("FR-226-AC-13", "FR-226-AC-16")]
#[test]
fn logical_scope_preserves_identity_before_retention_and_native_allocation_requested() {
    for bound in [0, 3] {
        let request = Cancel::new();
        let owner = DiagnosticBudget::new(bound, LIMITS, &request);
        let cancel = owner.cancellation_token();
        let mut admission = Logical::new(&owner);
        let mut output = Vec::new();
        assert_eq!(
            scope(&mut admission, &cancel).append(&mut output, b"abcd"),
            Err(ModelKeyError::Denied)
        );
        assert_eq!(
            admission.first,
            Some(BudgetStop::Limit(LimitExceeded::new(
                Setting::AnalysisRetainedBytes,
                bound,
                4
            )))
        );
        assert!(
            admission.requests.is_empty(),
            "logical denial precedes native growth"
        );
        assert!(output.is_empty());
        assert_eq!(owner.usage().retained_bytes, 0);
    }
    let request = Cancel::new();
    let owner = DiagnosticBudget::new(8, LIMITS, &request);
    let cancel = owner.cancellation_token();
    let mut admission = Logical::new(&owner);
    let mut output = Vec::new();
    {
        let mut scope = scope(&mut admission, &cancel);
        scope.identity.input_bytes = 3;
        assert_eq!(
            scope.append(&mut output, b"abcd"),
            Err(ModelKeyError::Encoding(EncodingRefusal::Limit(
                LimitExceeded::new(Setting::IdentityInputBytes, 3, 4)
            )))
        );
    }
    assert!(admission.first.is_none());
    assert!(admission.requests.is_empty());
    assert_eq!(owner.usage().retained_bytes, 0);
    admission.fail_allocation = true;
    let failure = scope(&mut admission, &cancel).append(&mut output, b"abcd");
    let requested =
        fsv_failing_allocator::disarm().expect("ORIGINAL Vec allocation actually failed");
    assert_eq!(requested, 4);
    assert_eq!(
        failure,
        Err(ModelKeyError::Encoding(EncodingRefusal::Allocation {
            requested
        }))
    );
    assert!(
        admission.first.is_none(),
        "physical failure is not a grant denial"
    );
    assert!(output.is_empty());
    assert_eq!(
        owner.usage().retained_bytes,
        4,
        "the admitted charge is never refunded"
    );
    admission.fail_allocation = false;
    scope(&mut admission, &cancel)
        .append(&mut output, b"abcd")
        .expect("same-owner disarmed retry fits");
    assert_eq!(output, b"abcd");
    assert_eq!(owner.usage().retained_bytes, 8);
}

// Existing ordinary callers own physical capacity. Neither new default hook
// creates a counter nor adds a cancellation poll on their original route.
struct Physical {
    storage: usize,
    work: u64,
}
impl Reservation for Physical {
    fn reserve(&mut self, bytes: usize) -> Result<(), ReservationDenied> {
        self.storage += bytes;
        Ok(())
    }
}
impl IntegerDecimalBudget for Physical {
    fn work(&mut self, units: u64) -> Result<(), ReservationDenied> {
        self.work += units;
        Ok(())
    }
}
impl ModelKeyBudget for Physical {
    fn integer(&mut self, _: &Integer) -> Result<(), ReservationDenied> {
        Ok(())
    }
}

#[trace("FR-226-AC-13")]
#[test]
fn ordinary_scope_keeps_original_physical_counters_and_cancel_poll_order() {
    let polls = Arc::new(AtomicUsize::new(0));
    let count = Arc::clone(&polls);
    let cancel = Cancel::observing(move || {
        count.fetch_add(1, Ordering::Relaxed);
    });
    let mut admission = Physical {
        storage: 0,
        work: 0,
    };
    let mut output = Vec::new();
    {
        let scope = scope(&mut admission, &cancel);
        scope
            .append(&mut output, b"abcd")
            .expect("first physical block");
        scope.append(&mut output, b"e").expect("reallocation");
        scope.append(&mut output, b"f").expect("spare capacity");
    }
    assert_eq!(output, b"abcdef");
    assert_eq!(admission.storage, 12, "unchanged physical targets4 then8");
    assert_eq!(admission.work, 6, "unchanged actual output-copy work");
    assert_eq!(
        polls.load(Ordering::Relaxed),
        10,
        "original two work polls plus two per growth"
    );
}

#[trace("FR-226-AC-13")]
#[test]
fn logical_scope_zero_data_owes_no_allocation_or_retained_charge() {
    let request = Cancel::new();
    let owner = DiagnosticBudget::new(0, LIMITS, &request);
    let cancel = owner.cancellation_token();
    let mut admission = Logical::new(&owner);
    let mut output = Vec::new();
    let mut entries = Vec::<u64>::new();
    {
        let scope = scope(&mut admission, &cancel);
        scope
            .append(&mut output, b"")
            .expect("empty original payload");
        scope
            .reserve(&mut entries, 0)
            .expect("no new native entries");
    }
    assert!(output.is_empty());
    assert!(entries.is_empty());
    assert!(admission.requests.is_empty());
    assert!(admission.first.is_none());
    assert_eq!(owner.usage().retained_bytes, 0);
    assert_eq!(owner.usage().work_units, 0);
}

#[trace("FR-226-AC-13")]
#[test]
fn diagnostic_value_projection_forwards_both_hooks_through_the_run_owner() {
    let request = Cancel::new();
    let _counting = request.count_charges();
    let owner = DiagnosticBudget::new(100_000, LIMITS, &request);
    let cancel = owner.cancellation_token();
    let mut admission = Logical::new(&owner);
    let original = Value::Boolean(true);
    let expected =
        value_for_test(&original, Typing::none()).expect("ordinary original native projection");
    let result = value_bytes(
        &original,
        Typing::none(),
        IDENTITY,
        &mut super::super::SingleOwnerRunBudget::new(&mut admission),
        &cancel,
    )
    .expect("diagnostic original native projection");
    assert_eq!(result, expected);
    assert!(
        admission.initializations > 0,
        "actual local initialized slots/bytes reach the SAME owner"
    );
    assert!(
        !admission.requests.is_empty(),
        "physical requests retain their separate permission edge"
    );
    assert!(admission.first.is_none());
    assert_eq!(
        request.charges(),
        0,
        "diagnostic scope never polls the verdict request handle"
    );
}
