// SPDX-License-Identifier: AGPL-3.0-or-later
//! Snapshot construction for the shared semantic incomplete result.

use filament_semantic_value::incomplete::IncompleteCoded;
pub use fsl_foundation::semantic_incomplete::SemanticIncomplete;
use ix_trace_rs::implements;

/// Copies shared cause data once at the FSL evaluator boundary.
#[implements("FR-090-AC-27")]
pub fn snapshot(cause: Box<dyn IncompleteCoded>) -> SemanticIncomplete {
    let code = cause.catalog_code();
    let occurrence_index = cause.occurrence_index();
    SemanticIncomplete {
        code: code.code().to_owned(),
        cause: code.cause().to_owned(),
        fields: fsl_foundation::semantic_incomplete::IncompleteFields::Unprojected,
        occurrence_index,
        value_path: None,
        source: Some(cause),
    }
}

#[cfg(test)]
mod tests {
    use super::{snapshot, IncompleteCoded, SemanticIncomplete};
    use filament_semantic_value::catalog::CatalogCode;
    use ix_trace_rs::trace;

    #[derive(Debug)]
    struct CauseWithoutProjection;

    impl IncompleteCoded for CauseWithoutProjection {
        fn catalog_code(&self) -> CatalogCode {
            CatalogCode::new("incomplete_population", "unclosed-subtypes")
        }

        fn occurrence_index(&self) -> Option<usize> {
            Some(4)
        }
    }

    /// FR-090-AC-27: snapshot preserves present catalog fields and occurrence identity.
    #[test]
    #[trace("FR-090-AC-27")]
    fn snapshot_preserves_native_path_and_keeps_unprojected_fields_absent() {
        let actual = snapshot(Box::new(CauseWithoutProjection));
        assert_eq!(actual.code, "incomplete_population");
        assert_eq!(actual.cause, "unclosed-subtypes");
        assert!(matches!(
            actual.fields,
            fsl_foundation::semantic_incomplete::IncompleteFields::Unprojected
        ));
        assert_eq!(actual.occurrence_index, Some(4));
        assert!(actual.source_value_path().is_none());
        assert!(actual.source.is_some());
    }
}

#[cfg(test)]
mod qsl4250_transport_probe {
    use fsl_foundation::budget::{DiagnosticCause, DiagnosticGrant, DiagnosticStop};
    use ix_trace_rs::trace;
    use serde_json::json;
    fn grant() -> DiagnosticGrant {
        DiagnosticGrant {
            retained_bytes: 4096,
            max_candidates: 3,
            scalar_limits: filament_exact::ScalarLimits {
                work_units: 256,
                projection_bytes: 4096,
                ..crate::test_support::scalar_limits()
            },
        }
    }

    // Bounded QSL-4250 transport probes; these do not claim VM or caller-route coverage.
    fn semantic_incomplete_transport_probe(index: usize) -> DiagnosticCause<serde_json::Value> {
        use filament_semantic_value::incomplete::{IncompleteCoded, UnavailableObservation};
        use filament_semantic_value::value_path::{
            InvocationBinding, InvocationIdentity, ObservationIdentity, RuntimeValuePath,
            ValuePathStep, ValuePathSubject,
        };
        use std::boxed::Box;
        use std::vec;
        let path = RuntimeValuePath {
            observation: ObservationIdentity {
                authority: "test".into(),
                identity: "selected-observation".into(),
            },
            subject: ValuePathSubject::Invocation {
                invocation: InvocationIdentity::Observation(ObservationIdentity {
                    authority: "test".into(),
                    identity: "independent-invocation".into(),
                }),
                binding: InvocationBinding::Parameter("input".into()),
            },
            steps: vec![ValuePathStep::Member("items".into())],
        };
        let mut owner = fsl_foundation::budget::OutputAdmission::new(
            fsl_foundation::budget::OutputAdmissionLimits {
                work_units: 256,
                output_bytes: 4096,
            },
        );
        let original = UnavailableObservation::new(index)
            .attach_value_path(path, index, &mut |request| {
                owner.admit_value_funding(request)
            })
            .expect("the real SDK attaches the terminal source occurrence under its finite owner");
        assert!(
            matches!(original.value_path().unwrap().steps.last(), Some(ValuePathStep::Index(actual)) if *actual == u64::try_from(index).unwrap())
        );
        let fields = filament_semantic_value::catalog::projection::incomplete_fields_with_funding(
            &original,
            &mut |request| owner.admit_value_funding(request),
        )
        .expect("the original field projection is funded")
        .expect("the concrete family supports projection");
        let semantic_location = filament_semantic_value::location::ExpressionLocation::root(
            filament_semantic_value::location::ExpressionOwner::Expression,
        )
        .child(index);
        let value_path = fsl_foundation::runtime_value_path_wire::RuntimeValuePathWire::project(
            original.value_path().unwrap(),
            &mut |request| owner.admit_value_funding(request),
        )
        .expect("the original path projection is funded");
        let location = fsl_foundation::expression_location_wire::ExpressionLocationWire::project(
            &semantic_location,
            &mut |request| owner.admit_value_funding(request),
        )
        .expect("the actual semantic location is funded");
        DiagnosticCause::from_native(
            DiagnosticStop::ProjectedFamilyIncomplete {
                value_path: Box::new(value_path),
                location: Box::new(location),
                code: original.catalog_code(),
                fields: fields.map(Box::new),
                occurrence_index: Some(Box::new(index)),
                source: Box::new(original),
            },
            Some(json!({"native":"independent-diagnostic-point"})),
            &grant(),
        )
        .expect("the original semantic result is admitted by the shared transport")
    }

    #[trace("FSpec-FR-331-AC-87")]
    #[test]
    fn semantic_incomplete_transport_probe_uses_the_public_cause_kind() {
        for index in [0, 1, 3] {
            let wire = serde_json::to_value(semantic_incomplete_transport_probe(index)).unwrap();
            assert_eq!(
                wire["type"], "semantic-incomplete",
                "source index {index}: {wire}"
            );
        }
    }

    #[trace("FSpec-FR-331-AC-87", "FSpec-FR-145-AC-15")]
    #[test]
    fn semantic_incomplete_transport_probe_retains_the_original_typed_path() {
        for index in [0, 1, 3] {
            let wire = serde_json::to_value(semantic_incomplete_transport_probe(index)).unwrap();
            assert_eq!(
                wire["value_path"]["steps"]
                    .as_array()
                    .unwrap()
                    .last()
                    .unwrap()["index"],
                index
            );
            assert!(
                wire.get("value_path").is_some(),
                "source index {index}: original SDK path is absent: {wire}"
            );
        }
    }

    #[trace("FSpec-FR-331-AC-87", "FSpec-FR-331-AC-80")]
    #[test]
    fn semantic_incomplete_transport_probe_writer_is_accepted_by_its_strict_reader() {
        for index in [0, 1, 3] {
            let wire = serde_json::to_value(semantic_incomplete_transport_probe(index)).unwrap();
            let read = serde_json::from_value::<DiagnosticCause<serde_json::Value>>(wire.clone())
            .unwrap_or_else(|error| panic!("source index {index}: writer output refuses in its own reader: {error}; {wire}"));
            assert_eq!(serde_json::to_value(read).unwrap(), wire);
        }
    }

    #[trace("FSpec-FR-331-AC-87")]
    #[test]
    fn semantic_incomplete_reader_refuses_missing_forged_or_malformed_payloads() {
        let valid = serde_json::to_value(semantic_incomplete_transport_probe(3)).unwrap();
        let admission_alias = json!({
            "type":"refused",
            "diagnostic":{"code":"unavailable_observation","cause":"missing-required-valuation"}
        });
        assert!(
            serde_json::from_value::<DiagnosticCause<serde_json::Value>>(admission_alias).is_err()
        );
        assert!(DiagnosticCause::<serde_json::Value>::from_native(
            DiagnosticStop::FamilyRefused {
                code: filament_semantic_value::catalog::CatalogCode::new(
                    "unavailable_observation",
                    "missing-required-valuation"
                ),
                fields: None,
            },
            None,
            &grant(),
        )
        .is_err());
        for member in ["code", "cause", "fields", "location", "value_path"] {
            let mut malformed = valid.clone();
            malformed.as_object_mut().unwrap().remove(member);
            assert!(
                serde_json::from_value::<DiagnosticCause<serde_json::Value>>(malformed).is_err(),
                "missing {member}"
            );
        }
        for (pointer, replacement) in [
            ("/code", json!("other")),
            ("/cause", json!("other")),
            ("/fields", json!([])),
            ("/value_path/steps", json!([])),
            (
                "/value_path/steps/1",
                json!({"tag":"member","name":"not-an-index"}),
            ),
            ("/value_path/steps/1/index", json!("3")),
            (
                "/value_path/steps/1/index",
                json!(9_007_199_254_740_992_u64),
            ),
            ("/value_path/root/observation/identity", json!("")),
            ("/value_path/root/subject", json!({"tag":"invocation"})),
            ("/location/path", json!(["3"])),
        ] {
            let mut malformed = valid.clone();
            *malformed.pointer_mut(pointer).unwrap() = replacement;
            assert!(
                serde_json::from_value::<DiagnosticCause<serde_json::Value>>(malformed.clone())
                    .is_err(),
                "accepted {pointer}: {malformed}"
            );
        }
        for pointer in [
            "",
            "/value_path",
            "/value_path/root",
            "/value_path/steps/1",
            "/location",
        ] {
            let mut malformed = valid.clone();
            malformed
                .pointer_mut(pointer)
                .unwrap()
                .as_object_mut()
                .unwrap()
                .insert("extra".into(), json!(true));
            assert!(
                serde_json::from_value::<DiagnosticCause<serde_json::Value>>(malformed).is_err(),
                "extra member at {pointer}"
            );
        }
    }

    #[trace("FSpec-FR-331-AC-87", "FSpec-FR-145-AC-15")]
    #[test]
    fn semantic_incomplete_preserves_independent_roots_location_and_large_index() {
        let index = usize::try_from(9_007_199_254_740_992_u64).unwrap();
        let wire = serde_json::to_value(semantic_incomplete_transport_probe(index)).unwrap();
        assert_eq!(
            wire["value_path"]["root"]["observation"]["identity"],
            "selected-observation"
        );
        assert_eq!(
            wire["value_path"]["root"]["subject"]["invocation"]["identity"],
            "independent-invocation"
        );
        assert_eq!(
            wire["value_path"]["steps"],
            json!([
                {"tag":"member","name":"items"},
                {"tag":"index","index":"9007199254740992"}
            ])
        );
        assert_eq!(
            wire["location"],
            json!({"declaration":{"kind":"expression"},"path":["9007199254740992"]})
        );
        assert_eq!(
            wire["where"],
            json!({"native":"independent-diagnostic-point"})
        );
        let read =
            serde_json::from_value::<DiagnosticCause<serde_json::Value>>(wire.clone()).unwrap();
        assert_eq!(serde_json::to_value(read).unwrap(), wire);
    }
}
