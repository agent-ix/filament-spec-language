// SPDX-License-Identifier: AGPL-3.0-or-later
//! Actual original graph/world owners; no replacement type environment.
//! Native Arc lifetime and acquisition components do not qualify H's GC or
//! Stream's separate catalog/observation materializer consumption.

use super::{origin_custody_tests::fixture, ModelSystem};
use filament_exact::{Cancel, CancelCause, Charge, ChargePoint, Integer, ScalarLimits};
use filament_semantic_value::declaration::TypeEnvironment;
use filament_semantic_value::relationship_extent::TypeEnvironmentOwner;
use fsl_foundation::budget::{BudgetStop, DiagnosticBudget};
use ix_trace_rs::trace;
use std::sync::Arc;

const LIMITS: ScalarLimits = ScalarLimits {
    integer_bits: 100_000,
    decimal_digits: 100_000,
    scale_expansion: 100_000,
    text_input_bytes: 100_000,
    projection_bytes: 100_000,
    text_scalars: 100_000,
    normalized_scalars: 100_000,
    unit_edges: 100_000,
    value_occurrences: 100_000,
    work_units: 100_000,
    result_units: 100_000,
};

#[trace("FR-226-AC-13", "FR-533-AC-6")]
#[test]
fn production_source_and_bare_models_retain_the_original_environment_owner_after_input_drop() {
    let cancel = Cancel::new();
    let _polls = cancel.count_charges();
    let grant = DiagnosticBudget::new(16, LIMITS, &cancel);
    // Bookkeeping capacity belongs to fixture setup, not the measured native
    // Arc acquisition or a claimed diagnostic output-container admission.
    let mut held: Vec<(Arc<dyn TypeEnvironmentOwner>, *const TypeEnvironment)> =
        Vec::with_capacity(2);
    let mut probes = Vec::with_capacity(2);
    fixture(|source, bare| {
        for system in [&source, &bare] {
            let actual = system
                .reference_model()
                .retained_type_environment_owner()
                .expect("actual production source/Bare owner, not standalone Owned");
            assert!(
                std::ptr::eq(actual.type_environment(), system.input().types),
                "the direct field is the ORIGINAL input environment, not a clone"
            );
            let count = Arc::strong_count(actual);
            let again = system
                .reference_model()
                .retained_type_environment_owner()
                .expect("same owner");
            assert!(Arc::ptr_eq(actual, again));
            assert_eq!(
                Arc::strong_count(actual),
                count,
                "get-only access acquires no pin"
            );
            probes.push(Arc::downgrade(actual));
            let address = actual.type_environment() as *const TypeEnvironment;
            grant
                .charge(Charge::new(ChargePoint::GraphEdge).work(Integer::from(1u64)))
                .expect("actual Arc copy work");
            grant.retain(8).expect("actual new retained reference");
            let pin = Arc::clone(actual); // Immediately follows the final grant.
            held.push((pin, address));
        }
    });
    // The fixture's CheckedPackage/PackageModelInput/world and both systems
    // are gone. The actual native broader root alone retains its direct field.
    assert_eq!(held.len(), 2);
    for ((owner, address), probe) in held.iter().zip(&probes) {
        assert_eq!(owner.type_environment() as *const _, *address);
        assert!(probe.strong_count() > 0);
        assert!(
            owner.type_environment().object_types().next().is_some(),
            "the original native declarations remain usable after caller drop"
        );
    }
    assert_eq!(grant.usage().retained_bytes, 16);
    assert_eq!(grant.usage().work_units, 2);
    drop(held);
    for probe in probes {
        assert!(
            probe.upgrade().is_none(),
            "actual broader owner is released"
        );
    }
    assert_eq!(cancel.charges(), 0);
    assert_eq!(cancel.tripped(), None);
}

#[trace("FR-226-AC-13", "FR-226-AC-16")]
#[test]
fn real_owner_arc_acquisition_keeps_zero_n_and_cancel_denial_before_the_new_pin() {
    fixture(|source, bare| {
        for system in [&source, &bare] {
            let actual = system
                .reference_model()
                .retained_type_environment_owner()
                .expect("actual owner");
            for (retained, work, cancelled) in [
                (0, 1, false),
                (7, 1, false),
                (8, 0, false),
                (8, 1, false),
                (9, 2, false),
                (8, 1, true),
            ] {
                let cancel = Cancel::new();
                let _polls = cancel.count_charges();
                let grant = DiagnosticBudget::new(
                    retained,
                    ScalarLimits {
                        work_units: work,
                        ..LIMITS
                    },
                    &cancel,
                );
                if cancelled {
                    grant.cancel(CancelCause::Requested);
                }
                let count = Arc::strong_count(actual);
                // This is the native Arc copy COMPONENT, not a replacement
                // consumer or a test claiming Stream's pending code is paid.
                let copy = grant
                    .charge(Charge::new(ChargePoint::GraphEdge).work(Integer::from(1u64)))
                    .and_then(|()| grant.retain(8))
                    .map(|()| Arc::clone(actual));
                if !cancelled && retained >= 8 && work >= 1 {
                    let pin = copy.expect("actual N/N+1 native handle");
                    assert!(Arc::ptr_eq(&pin, actual));
                    assert_eq!(Arc::strong_count(actual), count + 1);
                    assert_eq!(grant.usage().retained_bytes, 8);
                    assert_eq!(grant.usage().work_units, 1);
                    drop(pin);
                } else {
                    let denied = copy.expect_err("no actual Arc acquisition after denial");
                    if cancelled {
                        assert_eq!(denied, BudgetStop::Cancelled(CancelCause::Requested));
                        assert_eq!(grant.usage().work_units, 0);
                    } else if work == 0 {
                        assert!(matches!(denied, BudgetStop::Accounting(_)));
                    } else {
                        assert!(matches!(denied, BudgetStop::Limit(_)));
                        assert_eq!(grant.usage().work_units, 1);
                    }
                    assert_eq!(grant.usage().retained_bytes, 0);
                }
                assert_eq!(Arc::strong_count(actual), count);
                assert_eq!(cancel.charges(), 0);
                assert_eq!(cancel.tripped(), None);
            }
        }
    });
}

#[trace("FR-226-AC-13", "FR-533-AC-6")]
#[test]
fn mixed_public_source_tables_keep_ordinary_owned_policy_without_false_graph_authority() {
    fixture(|source, bare| {
        assert!(!std::ptr::eq(source.input().types, bare.input().types));
        // Use ANOTHER genuine original environment, not a clone manufactured
        // to satisfy a retained-owner trait. Existing public mixing remains
        // ordinary input policy; it confers no unrelated source graph owner.
        let mut request = source.worker_request.clone();
        request.input.types = bare.input().types;
        assert!(request.input.source_package().is_some());
        let mixed = ModelSystem::new(request).expect("existing ordinary mixed-table acceptance");
        assert!(mixed
            .reference_model()
            .retained_type_environment_owner()
            .is_none());
        assert!(mixed.generated_initial().next().is_some());
    });
}
