// SPDX-License-Identifier: AGPL-3.0-or-later
//! Actual FSL cause-owner hook parity, before native VM integration.

use core::convert::Infallible;

use crate::test_support::context;
use filament_semantic_value::catalog::projection::{catalog_fields, ProjectionError};
use ix_trace_rs::trace;

use super::*;

#[trace("FR-226-AC-13", "FSpec-FR-331-AC-80")]
#[test]
fn original_fixed_field_causes_keep_ordinary_fields_through_controlled_owner() {
    let causes: Vec<Box<dyn CatalogCoded>> = vec![
        Box::new(NativeAllocation(usize::MAX)),
        Box::new(NonintegralNarrowing),
        Box::new(UnsupportedConstruct {
            what: "actual construct",
        }),
        Box::new(ProtocolClauseSnapshot::WrongAnchor {
            required: "pre",
            supplied: "post",
        }),
        Box::new(ProtocolClauseSnapshot::ForbiddenPreRead {
            read: "original read".to_owned(),
        }),
        Box::new(ObjectFieldIllTyped {
            field: "é".to_owned(),
        }),
        Box::new(NamedPopulationIncomplete {
            population: fsl_semantics::model::key::PopulationKey::decode("P".to_owned()),
            listed: true,
        }),
        Box::new(HistoryUnresolved {
            field: "x".to_owned(),
        }),
    ];
    let (bounds, storage) = context();
    for cause in causes {
        let expected = cause.catalog_fields();
        let fields = catalog_fields(&*cause, &bounds, &storage, &mut |_| Ok::<_, Infallible>(()))
            .expect("original native storage")
            .expect("actual FSL cause opted in");
        assert_eq!(fields.is_some(), expected.is_some());
        assert_eq!(
            fields
                .as_ref()
                .map(|fields| fields.iter().collect::<Vec<_>>()),
            expected.as_ref().map(|fields| fields
                .iter()
                .map(|(&name, text)| (name, text.as_str()))
                .collect::<Vec<_>>())
        );
    }
}

#[trace("FR-226-AC-13")]
#[test]
fn actual_cause_hook_preserves_every_original_native_request_denial_prefix() {
    let cause = ProtocolClauseSnapshot::WrongAnchor {
        required: "pre",
        supplied: "post",
    };
    let (bounds, storage) = context();
    let mut events: Vec<usize> = Vec::new();
    catalog_fields(&cause, &bounds, &storage, &mut |bytes| {
        events.push(bytes);
        Ok::<_, Infallible>(())
    })
    .unwrap()
    .unwrap();
    assert!(!events.is_empty());
    for denied in 0..events.len() {
        let mut observed = Vec::new();
        let error = catalog_fields(&cause, &bounds, &storage, &mut |bytes| {
            observed.push(bytes);
            if observed.len() == denied + 1 {
                Err(denied)
            } else {
                Ok(())
            }
        })
        .expect_err("the original caller denial stops this hook");
        assert!(matches!(error, ProjectionError::Caller(index) if index == denied));
        assert_eq!(observed, events[..=denied]);
    }
}

#[trace("FR-226-AC-13", "FSpec-FR-331-AC-80")]
#[test]
fn original_model_query_fixed_payloads_use_native_owner_and_never_parse_detail() {
    let key = filament_checked::key::DeclarationKey {
        package: "native-owner".to_owned(),
        node: "T".to_owned(),
    };
    let causes = vec![
        ModelRefusalCause::TypeMismatch,
        ModelRefusalCause::AbsentKey {
            binding: "P".to_owned(),
            key: vec![0xff, 0x00],
        },
        ModelRefusalCause::ancestor_steps(
            key.clone(),
            u64::MAX,
            fsl_foundation::Setting::AdmissionAncestorSteps,
        ),
        ModelRefusalCause::family_steps(key, 7),
        ModelRefusalCause::IntakeLimitExceeded {
            limit: fsl_semantics::model::refusal::IntakeLimit::InputBytes,
            bound: 7,
            actual: 8,
        },
    ];
    let (bounds, storage) = context();
    for cause in causes {
        let original = ModelQueryRefusal {
            cause,
            detail: "not a parsed payload or fallback".to_owned(),
        };
        let expected = original.catalog_fields();
        let native = catalog_fields(&original, &bounds, &storage, &mut |_| {
            Ok::<_, Infallible>(())
        })
        .unwrap()
        .unwrap();
        assert_eq!(native.is_some(), expected.is_some());
        assert_eq!(
            native
                .as_ref()
                .map(|fields| fields.iter().collect::<Vec<_>>()),
            expected.as_ref().map(|fields| fields
                .iter()
                .map(|(&name, text)| (name, text.as_str()))
                .collect::<Vec<_>>())
        );
    }
}
