// SPDX-License-Identifier: AGPL-3.0-or-later
//! Real checked type inputs and the original request budget. These compare
//! native query events, not whole context/GC or native storage recovery.

use super::text_tests::{CopyAdmission, LIMITS};
use super::Values;
use crate::simulation::model::{ModelKeyError, ModelKeyExpansionError};
use filament_checked::key::DeclarationKey;
use filament_exact::{Cancel, CancelCause, EffectiveId, OriginalDeclarationKey};
use filament_semantic_value::declaration::{AdmissionWorkError, TypeEnvironment};
use fsl_foundation::budget::{
    admit_value_funding_request, BudgetStop, DiagnosticBudget, DiagnosticUsage,
};
use ix_trace_rs::trace;

struct QueryInput<'a> {
    types: &'a TypeEnvironment,
    sub: &'a EffectiveId,
    sup: &'a EffectiveId,
    independent: bool,
    retained: u64,
    work: u64,
    cancelled: bool,
    late_cancel: bool,
}

fn query(
    input: QueryInput<'_>,
) -> (
    Result<bool, ModelKeyExpansionError>,
    DiagnosticUsage,
    Option<BudgetStop>,
) {
    let QueryInput {
        types,
        sub,
        sup,
        independent,
        retained,
        work,
        cancelled,
        late_cancel,
    } = input;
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
            // The actual public native query is an independent event oracle.
            // It borrows the exact same checked native identities.
            types
                .conforms_with_funding_ref(sub, sup, &mut |event| {
                    admit_value_funding_request(
                        event,
                        &mut admission,
                        &mut || ModelKeyError::Denied,
                        &mut || ModelKeyError::SizeOverflow,
                    )
                })
                .map_err(|original| match original {
                    AdmissionWorkError::Caller(original) => original.into(),
                    AdmissionWorkError::Environment(original) => {
                        panic!("no native storage failure was injected: {original:?}")
                    }
                })
        } else {
            let mut values = Values {
                meter,
                budget: &mut admission,
                record: &|_| panic!("a borrowed type query invokes no scalar evaluator"),
                stopped: None,
            };
            let result = values.conforms(types, sub, sup);
            if result.is_none() && late_cancel {
                let before = owner.usage();
                owner.cancel(CancelCause::Requested);
                assert!(values.conforms(types, sub, sup).is_none());
                assert_eq!(owner.usage(), before, "the original query stop wins");
            }
            values.required(result)
        }
    });
    assert_eq!(cancel.charges(), 0, "no verdict-owner charges");
    assert_eq!(cancel.tripped(), None);
    (result, owner.usage(), admission.stopped)
}

#[trace("FR-226-AC-13", "FR-226-AC-16")]
#[test]
fn borrowed_conformance_matches_native_events_without_owned_query_copies() {
    crate::simulation::model::origin_custody_tests::fixture(|source, bare| {
        for model in [source, bare] {
            let declared = model
                .type_identity(&DeclarationKey {
                    package: "example/config-version".to_owned(),
                    node: "ix://example/config-version/ConfigVersion".to_owned(),
                })
                .expect("the original checked object identity");
            let unknown = EffectiveId::new(
                None,
                OriginalDeclarationKey::new("query-fixture", "unknown-type"),
            );
            for target in [&declared, &unknown] {
                let expected = model.types.conforms(declared.clone(), target.clone());
                assert_eq!(expected, target == &declared);
                let native = query(QueryInput {
                    types: model.types,
                    sub: &declared,
                    sup: target,
                    independent: true,
                    retained: 1_000_000,
                    work: 1_000_000,
                    cancelled: false,
                    late_cancel: false,
                });
                assert_eq!(*native.0.as_ref().expect("original native query"), expected);
                assert!(native.2.is_none());
                let n = native.1;
                assert!(n.work_units > 0);
                for extra in [0, 1] {
                    let actual = query(QueryInput {
                        types: model.types,
                        sub: &declared,
                        sup: target,
                        independent: false,
                        retained: n.retained_bytes + extra,
                        work: n.work_units + extra,
                        cancelled: false,
                        late_cancel: false,
                    });
                    assert_eq!(*actual.0.as_ref().expect("Values borrowed query"), expected);
                    assert_eq!(actual.1, n, "no query-input copy fee is replayed");
                    assert!(actual.2.is_none());
                }
                for work in [0, n.work_units - 1] {
                    let native = query(QueryInput {
                        types: model.types,
                        sub: &declared,
                        sup: target,
                        independent: true,
                        retained: 1_000_000,
                        work,
                        cancelled: false,
                        late_cancel: false,
                    });
                    let actual = query(QueryInput {
                        types: model.types,
                        sub: &declared,
                        sup: target,
                        independent: false,
                        retained: 1_000_000,
                        work,
                        cancelled: false,
                        late_cancel: true,
                    });
                    assert!(native.0.is_err() && actual.0.is_err());
                    assert_eq!(actual.1, native.1);
                    assert_eq!(
                        actual.2, native.2,
                        "original owner denial survives late cancel"
                    );
                    assert!(actual.2.is_some());
                }
                let native = query(QueryInput {
                    types: model.types,
                    sub: &declared,
                    sup: target,
                    independent: true,
                    retained: 1_000_000,
                    work: 1_000_000,
                    cancelled: true,
                    late_cancel: false,
                });
                let actual = query(QueryInput {
                    types: model.types,
                    sub: &declared,
                    sup: target,
                    independent: false,
                    retained: 1_000_000,
                    work: 1_000_000,
                    cancelled: true,
                    late_cancel: false,
                });
                assert!(native.0.is_err() && actual.0.is_err());
                assert_eq!(actual.1, native.1);
                assert_eq!(actual.2, native.2);
                assert!(matches!(actual.2, Some(BudgetStop::Cancelled(_))));
            }
        }
    });
}
