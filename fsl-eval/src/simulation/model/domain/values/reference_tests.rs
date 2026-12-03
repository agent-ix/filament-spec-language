// SPDX-License-Identifier: AGPL-3.0-or-later
//! Original source/Bare effective identity and independent native copy events.
//! No node factory or borrowed-retainer hook is substituted by this control.

use super::text_tests::{CopyAdmission, LIMITS};
use super::Values;
use crate::simulation::model::{ModelKeyError, ModelKeyExpansionError};
use filament_checked::key::DeclarationKey;
use filament_exact::{Cancel, CancelCause, EffectiveId, IdentityCopyError};
use fsl_foundation::budget::{
    admit_value_funding_request, BudgetStop, DiagnosticBudget, DiagnosticUsage,
};
use ix_trace_rs::trace;

fn copy(
    input: &EffectiveId,
    independent: bool,
    retained: u64,
    work: u64,
    cancelled: bool,
    late_cancel: bool,
) -> (
    Result<EffectiveId, ModelKeyExpansionError>,
    DiagnosticUsage,
    Option<BudgetStop>,
    usize,
    usize,
) {
    let cancel = Cancel::new();
    let _polls = cancel.count_charges();
    let owner = DiagnosticBudget::new(
        retained,
        filament_exact::ScalarLimits {
            work_units: work,
            ..LIMITS
        },
        &cancel,
    );
    if cancelled {
        owner.cancel(CancelCause::Requested);
    }
    let mut admission = CopyAdmission {
        owner: &owner,
        stopped: None,
        arm_after_permission: None,
        cancel_at_permission: false,
        physical_requests: 0,
        physical_bytes: 0,
        fail_physical: false,
    };
    let result = owner.with_invocation_meter(|meter| {
        if independent {
            // Independent ORIGINAL public native copier. Its actual events
            // go straight to the canonical mapper, without Values' adapter.
            input.try_clone_with_funding(&mut |event| {
                admit_value_funding_request(
                    event,
                    &mut admission,
                    &mut || ModelKeyError::Denied,
                    &mut || ModelKeyError::SizeOverflow,
                )
            }).map_err(|original| match original {
                IdentityCopyError::Policy(original) => original.into(),
                IdentityCopyError::Allocation { requested } => {
                    panic!("unexpected real allocator refusal {requested}; no failure was injected")
                }
                IdentityCopyError::Capacity { requested } => {
                    panic!("the original finite checked identity overflowed {requested}")
                }
            })
        } else {
            let mut values = Values {
                meter,
                budget: &mut admission,
                record: &|_| panic!("identity copying invokes no scalar evaluator"),
                stopped: None,
            };
            let copied = values.effective_copy(input);
            if copied.is_none() && late_cancel {
                let before = owner.usage();
                owner.cancel(CancelCause::Requested);
                assert!(values.effective_copy(input).is_none());
                assert_eq!(owner.usage(), before, "the saved original failure wins");
            }
            values.required(copied)
        }
    });
    assert_eq!(cancel.charges(), 0);
    assert_eq!(cancel.tripped(), None);
    (
        result,
        owner.usage(),
        admission.stopped,
        admission.physical_requests,
        admission.physical_bytes,
    )
}

#[trace("FR-226-AC-13", "FR-226-AC-16")]
#[test]
fn original_source_and_bare_effective_copy_matches_native_events_and_denied_prefix() {
    crate::simulation::model::origin_custody_tests::fixture(|source, bare| {
        for model in [&source, &bare] {
            let declaration = DeclarationKey {
                package: "example/config-version".to_owned(),
                node: "ix://example/config-version/ConfigVersion".to_owned(),
            };
            let input = model
                .type_identity(&declaration)
                .expect("original normalized identity");
            let expected = copy(&input, true, 1_000_000, 1_000_000, false, false);
            assert_eq!(expected.0.as_ref().expect("original native copier"), &input);
            assert!(expected.2.is_none());
            let n = expected.1;
            assert!(n.retained_bytes > 0 && n.work_units > 0);
            for extra in [0, 1] {
                let actual = copy(
                    &input,
                    false,
                    n.retained_bytes + extra,
                    n.work_units + extra,
                    false,
                    false,
                );
                assert_eq!(actual.0.as_ref().expect("actual Values helper"), &input);
                assert_eq!(
                    actual.1, n,
                    "native dispatch/owner/byte work must all be present"
                );
                assert!(actual.2.is_none());
                assert_eq!(
                    (actual.3, actual.4),
                    (expected.3, expected.4),
                    "original physical requests are separate"
                );
            }
            for (retained, work) in [
                (0, 1_000_000),
                (1_000_000, 0),
                (n.retained_bytes - 1, 1_000_000),
                (1_000_000, n.work_units - 1),
            ] {
                let native = copy(&input, true, retained, work, false, false);
                let actual = copy(&input, false, retained, work, false, true);
                assert!(native.0.is_err() && actual.0.is_err());
                assert_eq!(actual.1, native.1, "no native prefix is prepaid twice");
                assert_eq!(
                    actual.2, native.2,
                    "first owner data survives later cancellation"
                );
                assert_eq!((actual.3, actual.4), (native.3, native.4));
            }
            let cancelled = copy(&input, false, 1_000_000, 1_000_000, true, false);
            assert!(cancelled.0.is_err());
            assert_eq!(cancelled.1.work_units, 0);
            assert_eq!(cancelled.1.retained_bytes, 0);
            assert_eq!(
                cancelled.2,
                Some(BudgetStop::Cancelled(CancelCause::Requested))
            );
            assert_eq!(cancelled.3, 0);
        }
    });
}
