// SPDX-License-Identifier: AGPL-3.0-or-later
//! A package the strict reader refuses surfaces as the reader's own typed
//! refusal, never as a fault of a later step.

use super::*;
use crate::package_admission::{cause_spelling, CauseSpellingSerializer};
use crate::PackageAdmissionRefusal;

/// The emission of a package with one function, one member of whose wire
/// is replaced by an unknown member the reader refuses.
fn corrupted() -> (CheckedPackage, Emission) {
    let package = CheckedPackage::link(converted_equality::checked_graph(
        "function same using v(a: Text[0, 8; nfc], b: Text[0, 8; nfc]): Boolean pure { a = b }",
    ));
    let mut emission = emit(&package);
    let mut wire: Value = serde_json::from_slice(emission.package().bytes()).expect("wire");
    wire.as_object_mut()
        .expect("object")
        .insert("zz_unknown".to_owned(), json!(1));
    let bytes = serde_json::to_vec(&wire).expect("bytes");
    let identity = emission.package().identity().clone();
    emission.package =
        fsl_package_base::internal::emitted_package(&identity.name, &identity.lock, |_| {
            Ok::<_, ()>(bytes)
        })
        .expect("package");
    (package, emission)
}

#[test]
#[trace("FR-286-AC-2")]
fn a_refused_read_carries_the_readers_code_cause_and_pointer() {
    let (package, emission) = corrupted();
    let refusal = crate::read_evaluation_emission(
        &package,
        &emission,
        library(),
        &fsl_semantics::model::intake::ModelPackageInput::new(),
        V2ReadLimits::fixture(),
        crate::EmitLimits::fixture(),
        crate::SourceWitnessSupplier::new(&emission),
    )
    .err()
    .expect("the reader refuses the corrupted package");
    let typed = PackageAdmissionRefusal::of_import_view(&refusal, None).expect("a reader refusal");
    assert_eq!(typed.code, Code::InvalidPackage);
    assert_eq!(typed.cause, None);
    assert_eq!(typed.pointer.as_deref(), Some("/zz_unknown"));
}

#[test]
#[trace("FR-286-AC-2")]
fn a_refusal_spells_the_readers_cause_or_its_codes_default() {
    let refusal = |code, cause: Option<filament_contract_model::CheckedPackageRefusalCause>| {
        PackageAdmissionRefusal {
            limit: None,
            code,
            cause,
            pointer: Some("/claim_names/2".to_owned()),
            identity: None,
            reader_failure: None,
        }
    };
    assert_eq!(
        refusal(
            Code::InvalidPackage,
            Some(filament_contract_model::CheckedPackageRefusalCause::MissingMember)
        )
        .catalog_cause(),
        "missing-member"
    );
    assert_eq!(
        refusal(Code::InvalidPackage, None).catalog_cause(),
        "invalid-value"
    );
    assert_eq!(
        refusal(Code::ResourceExhausted, None).catalog_cause(),
        "insufficient-next-charge"
    );
    assert_eq!(
        refusal(Code::MissingImport, None).catalog_cause(),
        "missing-selection"
    );
}

/// A reader ceiling reached inside an evaluation read keeps the limit the
/// reader named, so the refusal names its setting (FR-255 Behavior 1).
#[test]
#[trace("FR-255-AC-1")]
fn a_reached_read_ceiling_names_its_setting_bound_and_actual() {
    use fsl_foundation::diagnostic::{LimitExceeded, StageFailure};
    use fsl_foundation::Setting;

    let ceiling = LimitExceeded::new(Setting::I2Nodes, 10_000, 10_001);
    let refusal = crate::ImportViewRefusal::Read {
        package: library(),
        refusal: Box::new(StageFailure::Limit(ceiling.clone())),
    };
    let typed = PackageAdmissionRefusal::of_import_view(&refusal, None).expect("a read ceiling");
    assert_eq!(typed.code, Code::ResourceExhausted);
    assert_eq!(typed.limit.as_deref(), Some(&ceiling));
}

/// The reader cause spelling is taken from the upstream enum serialization.
#[trace("TC-3217", "FR-110-AC-16")]
#[test]
fn cause_spelling_matches_the_upstream_serialized_variant() {
    use filament_contract_model::CheckedPackageRefusalCause as Cause;

    for cause in [
        Cause::MissingName,
        Cause::OperationLawMismatch,
        Cause::ClockReadOutsideConstraint,
    ] {
        let serialized = serde_json::to_value(cause).expect("the cause serializes");
        assert_eq!(
            cause_spelling(cause).expect("the cause is a unit variant"),
            serialized
                .as_str()
                .expect("the cause serializes as a string")
        );
    }

    #[derive(serde::Serialize)]
    enum NotUnit {
        Unit,
        Wrapped(u8),
    }
    assert!(serde::Serialize::serialize(&NotUnit::Wrapped(1), CauseSpellingSerializer).is_err());
    assert_eq!(
        serde::Serialize::serialize(&NotUnit::Unit, CauseSpellingSerializer)
            .expect("unit variants serialize"),
        "Unit"
    );
}
