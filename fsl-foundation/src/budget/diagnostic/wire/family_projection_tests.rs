// SPDX-License-Identifier: AGPL-3.0-or-later
//! Native controlled products at the shared transport boundary. These local
//! family owners exercise the public SDK hook; they do not claim VM/H coverage.

use alloc::boxed::Box;
use alloc::collections::BTreeMap;
use alloc::string::String;
use filament_exact::{ScalarLimits, ValueFundingError};
use filament_semantic_value::catalog::projection::{
    catalog_fields_with_funding, undefined_record_with_funding, FieldFormatter, ProjectionFailure,
};
use filament_semantic_value::catalog::{
    CatalogCode, CatalogCoded, UndefinedCoded, UndefinedReason, UndefinedRecord,
};
use ix_trace_rs::trace;
use serde_json::json;

use super::{DiagnosticCause, DiagnosticWireError};
use crate::budget::{DiagnosticGrant, DiagnosticStop};

fn grant() -> DiagnosticGrant {
    DiagnosticGrant {
        retained_bytes: 0,
        max_candidates: 0,
        scalar_limits: ScalarLimits {
            integer_bits: 0,
            decimal_digits: 0,
            scale_expansion: 0,
            text_input_bytes: 0,
            text_scalars: 0,
            normalized_scalars: 0,
            unit_edges: 0,
            value_occurrences: 0,
            work_units: 0,
            result_units: 0,
            projection_bytes: 0,
        },
    }
}

#[derive(Debug)]
struct NativeRefusal(Option<bool>);
impl CatalogCoded for NativeRefusal {
    fn catalog_code(&self) -> CatalogCode {
        // The projection test deliberately exercises optional payload fields;
        // allocation-failed requires `requested` under FR-990 and is not an
        // admissible pair for the empty-field controls below.
        CatalogCode::new("invalid_package", "invalid-package")
    }
    fn catalog_fields(&self) -> Option<BTreeMap<&'static str, String>> {
        panic!("the controlled consumer must not enter the allocating legacy getter")
    }
    fn project_catalog_fields(
        &self,
        output: &mut FieldFormatter<'_>,
    ) -> Result<Option<()>, ProjectionFailure> {
        match self.0 {
            None => Ok(None),
            Some(false) => Ok(Some(())),
            Some(true) => {
                output.text("requested", "17")?;
                Ok(Some(()))
            }
        }
    }
}

#[trace("FR-226-AC-13", "FSpec-FR-331-AC-80")]
#[test]
fn controlled_native_fields_move_into_shared_wire_without_legacy_projection() {
    for shape in [None, Some(false), Some(true)] {
        let original = NativeRefusal(shape);
        let fields =
            catalog_fields_with_funding(&original, &mut |_| Ok::<_, core::convert::Infallible>(()))
                .expect("native storage")
                .expect("original family opted in");
        let payload = fields
            .as_ref()
            .and_then(|fields| fields.get("requested"))
            .map(str::as_ptr);
        let projected: DiagnosticCause<()> = DiagnosticCause::from_native(
            DiagnosticStop::ProjectedFamilyRefused {
                code: original.catalog_code(),
                fields: fields.map(Box::new),
            },
            None,
            &grant(),
        )
        .expect("same original catalog pair");
        let Some(DiagnosticStop::ProjectedFamilyRefused { fields, .. }) = projected.native_stop()
        else {
            panic!("the original native product stays native");
        };
        assert_eq!(fields.is_some(), shape.is_some());
        assert_eq!(
            fields
                .as_ref()
                .and_then(|fields| fields.get("requested"))
                .map(str::as_ptr),
            payload,
            "transport moves the same native String buffer"
        );
        let wire = serde_json::to_value(&projected).unwrap();
        assert_eq!(wire["type"], "refused");
        assert_eq!(wire["diagnostic"]["code"], "invalid_package");
        assert_eq!(wire["diagnostic"]["cause"], "invalid-package");
        if shape == Some(true) {
            assert_eq!(wire["diagnostic"]["detail"], json!({"requested":"17"}));
        } else {
            assert!(wire["diagnostic"].get("detail").is_none());
        }
        let read: DiagnosticCause<()> = serde_json::from_value(wire.clone()).unwrap();
        assert_eq!(serde_json::to_value(read).unwrap(), wire);
    }
}

#[derive(Debug)]
struct NativeUndefined;
impl UndefinedCoded for NativeUndefined {
    fn undefined_record(&self) -> UndefinedRecord {
        panic!("the controlled consumer must not allocate a legacy undefined record")
    }
    fn project_undefined_record(
        &self,
        output: &mut FieldFormatter<'_>,
    ) -> Result<UndefinedReason, ProjectionFailure> {
        output.text("population", "P")?;
        output.text("key", "missing")?;
        Ok(UndefinedReason::AbsentKey)
    }
}

#[trace("FR-226-AC-13", "FR-226-AC-16", "FSpec-FR-331-AC-80")]
#[test]
fn native_undefined_product_keeps_reason_payload_and_requires_original_point() {
    let record = undefined_record_with_funding(&NativeUndefined, &mut |_| {
        Ok::<_, core::convert::Infallible>(())
    })
    .unwrap()
    .unwrap();
    let pointer = record.fields.get("key").unwrap().as_ptr();
    let error = DiagnosticCause::<serde_json::Value>::from_native_preserving(
        DiagnosticStop::ProjectedFamilyUndefined(record),
        None,
        &grant(),
    )
    .expect_err("undefined cannot invent a source point");
    assert_eq!(error.0, DiagnosticWireError::UndefinedLocusUnavailable);
    let DiagnosticStop::ProjectedFamilyUndefined(record) = error.1 else {
        panic!("failure returns the same native product by move");
    };
    assert_eq!(record.fields.get("key").unwrap().as_ptr(), pointer);
    let point = json!({"native":"supplied-format-point"});
    let projected = DiagnosticCause::from_native(
        DiagnosticStop::ProjectedFamilyUndefined(record),
        Some(point.clone()),
        &grant(),
    )
    .unwrap();
    let wire = serde_json::to_value(&projected).unwrap();
    assert_eq!(
        wire,
        json!({"type":"undefined-evaluation","where":point,"cause":"absent-key",
            "detail":{"key":"missing","population":"P"}})
    );
    let read: DiagnosticCause<serde_json::Value> = serde_json::from_value(wire.clone()).unwrap();
    assert_eq!(serde_json::to_value(read).unwrap(), wire);
}

#[trace("FR-226-AC-13", "FSpec-FR-331-AC-84")]
#[test]
fn controlled_native_field_owner_shares_closed_transition_guard_with_old_maps() {
    let fields = catalog_fields_with_funding(&NativeRefusal(Some(true)), &mut |_| {
        Ok::<_, core::convert::Infallible>(())
    })
    .unwrap()
    .unwrap();
    let error = DiagnosticCause::<()>::from_native_preserving(
        DiagnosticStop::ProjectedFamilyRefused {
            code: CatalogCode::new("invalid_model_transition", "noncanonical-identity"),
            fields: fields.map(Box::new),
        },
        None,
        &grant(),
    )
    .expect_err("identity semantic refusal has no detail");
    assert_eq!(error.0, DiagnosticWireError::InvalidCause);
    assert!(matches!(
        error.1,
        DiagnosticStop::ProjectedFamilyRefused {
            fields: Some(_),
            ..
        }
    ));
    let denied = catalog_fields_with_funding(&NativeRefusal(Some(true)), &mut |_| Err(17u8));
    assert!(matches!(denied, Err(ValueFundingError::Policy(17))));
}
