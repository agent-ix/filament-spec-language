// SPDX-License-Identifier: AGPL-3.0-or-later
//! QSL-2062: what the checker accepts and the emitter writes, the strict package reader
//! (IR's `read_checked_package`) admits.
//!
//! The ticket names `fsl-package/tests/emit_admit_agreement.rs`; the spine that takes a
//! source through S1 to S4 lives in `fsl-replay`, which sits above `fsl-package`, so the
//! suite lives here.
//!
//! Protocol-form generators exercise the cases that were previously outside the typed-value
//! generator. Their shared spine uses the config-version model fixture, so the checked source,
//! emitted bytes and strict reader all see the same selected model.
//! Exclusions (generator forms the suite leaves out until the ticket fixing each lands):
//! QSL-1142 (a FIFO channel with a value-type key, reader rule `equality_stable`) and
//! QSL-1903 (a protocol capture initializer with a divisor that may be zero, FR-381).
//! QSL-1137 (bounded channel payloads) and QSL-1136 (a role on a whole model) are Done and
//! are not excluded; the typed units this suite generates are value functions, which reach
//! none of the four forms, so the four named per-form cases (`bounded_channel_payloads_agree`,
//! `value_key_fifo_agrees`, `unproved_divisor_in_capture_is_refused_by_both`,
//! `whole_model_role_agrees`) need protocol and model unit generators that QSL-2054 does not
//! provide and are not written here.

use std::collections::BTreeMap;

#[path = "../../../tests/support/catalog_bound_mutations.rs"]
#[allow(dead_code)]
mod catalog_bound_mutations;

use filament_contract_model::{
    read_checked_package, CheckedPackageDispatchResult, CheckedPackageEvidence,
    CheckedPackageReadLimits, CheckedPackageV2,
};
use filament_exact::Cancel;
use fsl_bench::prop::{self, near_miss, unit};
use fsl_foundation::SourceIdentity;
use fsl_replay::spine::{
    self, DependencyInput, EmittedUnit, FrontEndFailure, PackageEmissionLimits, ParseRequest,
    SpineLimits,
};
use fsl_replay_base::test_support::{fixture_bounds, fixture_storage};
use ix_trace_rs::trace;
use proptest::prelude::*;

const CONFIG_MODEL: &[u8] =
    include_bytes!("../../../examples/config-version/model.semantic-ir.json");

fn emit(source: &str) -> Result<EmittedUnit, FrontEndFailure> {
    emit_with_model_documents(source, &[])
}

fn emit_with_config_model(source: &str) -> Result<EmittedUnit, FrontEndFailure> {
    emit_with_model_documents(source, &[CONFIG_MODEL])
}

fn emit_with_model_documents(
    source: &str,
    model_documents: &[&[u8]],
) -> Result<EmittedUnit, FrontEndFailure> {
    let cancel = Cancel::new();
    let identity = SourceIdentity::new("agent-ix", "emit-admit");
    let limits = SpineLimits::default();
    let packages = fsl_model_intake::package_input(
        model_documents.iter().copied(),
        fsl_replay_base::test_support::fixture_bounds(),
        fsl_replay_base::test_support::fixture_storage(),
    )
    .expect("the supplied model documents admit");
    let parsed = spine::parse(
        &ParseRequest {
            source: &identity,
            path: "generated.native",
            bytes: source.as_bytes(),
        },
        limits.source,
        &cancel,
    )?
    .into_value();
    let models = spine::select(
        &parsed,
        &packages,
        limits.model,
        fixture_bounds(),
        fixture_storage(),
    )?
    .into_value();
    let checked = spine::check(
        &parsed,
        fsl_replay::spine::UnitCheckOptions::new(
            "emit-admit".into(),
            &models,
            &DependencyInput::default(),
            limits,
            fixture_bounds(),
            fixture_storage(),
        ),
    )?
    .into_value();
    Ok(spine::package(&checked, PackageEmissionLimits::default(), &cancel)?.into_value())
}

fn protocol_source(members: &str) -> String {
    format!(
        "language \"ix:native\" edition \"1-draft\";\n\
         profile p = \"filament.protocol.finite-global/v1\";\n\
         model M = \"example/config-version\";\n\
         protocol Flow using p over (input: M::ConfigVersion) on origin {{\n\
             role Buyer on M::ConfigVersion;\n\
             role Seller on M::ConfigVersion;\n\
             {members}\n\
             run sequence Main {{ }}\n\
             finish End as (outcome: Boolean) {{ true }};\n\
         }}\n"
    )
}

fn protocol_capture_source(capture: &str) -> String {
    format!(
        "language \"ix:native\" edition \"1-draft\";\n\
         profile p = \"filament.protocol.finite-global/v1\";\n\
         model M = \"example/config-version\";\n\
         protocol Flow using p over (input: M::ConfigVersion) on each (x: M::VersionNumber) when (true) {{\n\
             {capture}\n\
             role Buyer on M::ConfigVersion;\n\
             role Seller on M::ConfigVersion;\n\
             run sequence Main {{ }}\n\
             finish End as (outcome: Boolean) {{ true }};\n\
         }}\n"
    )
}

fn admit_with_catalog(
    bytes: &[u8],
    catalog: &fsl_semantics::library::bundle::DefinitionCatalog,
    limits: fsl_package::V2ReadLimits,
) -> Result<CheckedPackageV2, fsl_package::PackageAdmissionRefusal> {
    let evidence = fsl_package::checked_package_evidence(
        &fsl_semantics::model::intake::ModelPackageInput::new(),
        &BTreeMap::new(),
    )
    .expect("empty evidence admits");
    let fixture = fsl_replay_base::test_support::FixtureContext::new();
    fsl_package::admit_checked_package_with_catalog(
        bytes,
        &evidence,
        catalog,
        limits,
        fixture.bounds(),
        fixture.storage(),
    )
}

fn read(emitted: &EmittedUnit) -> CheckedPackageDispatchResult {
    let mut evidence = emitted.evidence().clone();
    evidence
        .insert_domain_package_document("example/config-version", CONFIG_MODEL)
        .expect("the selected model is supplied to the strict reader");
    read_checked_package(
        emitted.package().bytes(),
        CheckedPackageReadLimits::bounded(),
        &evidence,
    )
}

fn catalog_free_evidence(bytes: &[u8]) -> CheckedPackageEvidence {
    let package: serde_json::Value = serde_json::from_slice(bytes).expect("package JSON");
    let mut evidence = CheckedPackageEvidence::new();
    for feature in package["lock"]["required_features"]
        .as_array()
        .expect("required features")
    {
        evidence.support_feature(feature.as_str().expect("feature identity"));
    }
    evidence
}

/// Provenance: QSL-2062 P1. A unit the checker accepts is emitted and the strict reader admits it.
#[test]
fn checker_accepted_units_are_emitted_and_admitted() {
    prop::run(
        "checker_accepted_units_are_emitted_and_admitted",
        prop::config(256),
        &unit::package_units(),
        |input| {
            let source = input.source();
            let emitted = emit(&source).map_err(|error| {
                TestCaseError::fail(format!("checker or emitter: {error:?}\n{source}"))
            })?;
            match read(&emitted) {
                CheckedPackageDispatchResult::AdmittedV2(_) => Ok(()),
                other => Err(TestCaseError::fail(format!("reader: {other:?}\n{source}"))),
            }
        },
    )
    .unwrap();
}

/// FR-880-AC-10: generated bounded channel payloads survive checking, emission and strict read.
#[test]
#[trace("TC-2503", "FR-880-AC-10", "FSpec-FR-726-AC-1")]
fn bounded_channel_payloads_agree() {
    prop::run(
        "bounded_channel_payloads_agree",
        prop::config(256),
        &unit::bounded_channel_payloads(),
        |payload| {
            let source = protocol_source(&format!(
                "channel Channel from Buyer to Seller carries {payload} ordering unordered \
                 delivery unknown capacity 4 overflow block;"
            ));
            let emitted = emit_with_config_model(&source).map_err(|error| {
                TestCaseError::fail(format!("checker or emitter: {error:?}\n{source}"))
            })?;
            match read(&emitted) {
                CheckedPackageDispatchResult::AdmittedV2(_) => Ok(()),
                other => Err(TestCaseError::fail(format!(
                    "strict reader: {other:?}\n{source}"
                ))),
            }
        },
    )
    .unwrap();
}

/// FR-881-AC-2: a model-owned value type used as a FIFO key is admitted on both sides.
#[test]
#[trace("TC-2504", "FR-881-AC-2", "FSpec-FR-726-AC-2")]
fn value_key_fifo_agrees() {
    prop::run(
        "value_key_fifo_agrees",
        prop::config(256),
        &unit::fifo_value_key_names(),
        |channel| {
            let source = protocol_source(&format!(
                "channel {channel} from Buyer to Seller carries M::VersionNumber \
                 ordering fifo by (key: M::VersionNumber) {{ key }} \
                 delivery unknown capacity 4 overflow block;"
            ));
            let emitted = emit_with_config_model(&source).map_err(|error| {
                TestCaseError::fail(format!("checker or emitter: {error:?}\n{source}"))
            })?;
            match read(&emitted) {
                CheckedPackageDispatchResult::AdmittedV2(_) => Ok(()),
                other => Err(TestCaseError::fail(format!(
                    "strict reader: {other:?}\n{source}"
                ))),
            }
        },
    )
    .unwrap();
}

/// FR-381-AC-3 / TC-1057: an unproved divisor in a protocol capture is refused
/// by the checker before emission, so no bytes reach the strict reader. The
/// shared missing-import case below checks a refusal code at both boundaries.
#[test]
#[trace("FR-381-AC-3", "TC-1057")]
fn unproved_divisor_in_capture_is_refused_before_emission() {
    prop::run(
        "unproved_divisor_in_capture_is_refused_before_emission",
        prop::config(256),
        &unit::unproved_capture_dividends(),
        |dividend| {
            let source = protocol_capture_source(&format!(
                "capture remainder: Boolean = {dividend} mod (1 - 1) >= 0;"
            ));
            let failure = emit_with_config_model(&source).expect_err("capture must be refused");
            let refusal = failure.into_refused().map_err(|stopped| {
                TestCaseError::fail(format!(
                    "not a typed checker refusal: {stopped:?}\n{source}"
                ))
            })?;
            prop_assert_eq!(
                refusal.code().as_str(),
                "undefined_expression",
                "{:?}\n{}",
                refusal,
                source
            );
            prop_assert_eq!(refusal.cause(), Some("unproved-nonzero"), "{}", source);
            Ok(())
        },
    )
    .unwrap();

    let safe_divisor = protocol_capture_source("capture remainder: Boolean = 6 mod 2 >= 0;");
    let failure = emit_with_config_model(&safe_divisor)
        .expect_err("integer mod with a proved nonzero divisor remains profile-prohibited");
    let refusal = failure
        .into_refused()
        .expect("the profile prohibition is a typed refusal");
    assert_eq!(refusal.code().as_str(), "unsupported_construct");
}

/// FR-383-AC-68 / TC-2020: a static role on the selected whole model survives S4 and I2.
#[test]
#[trace("FR-383-AC-68", "TC-2020", "FSpec-FR-465-AC-13")]
fn whole_model_role_agrees() {
    prop::run(
        "whole_model_role_agrees",
        prop::config(256),
        &unit::whole_model_role_names(),
        |role| {
            let source = protocol_source(&format!("role {role} on M;"));
            let emitted = emit_with_config_model(&source).map_err(|error| {
                TestCaseError::fail(format!("checker or emitter: {error:?}\n{source}"))
            })?;
            match read(&emitted) {
                CheckedPackageDispatchResult::AdmittedV2(_) => Ok(()),
                other => Err(TestCaseError::fail(format!(
                    "strict reader: {other:?}\n{source}"
                ))),
            }
        },
    )
    .unwrap();
}

/// QSL-2062 P2: the same missing model import receives `missing_import` from
/// checking and strict package reading.
#[test]
#[trace("FR-060-AC-7", "TC-908")]
fn shared_form_refusal_codes_agree() {
    prop::run(
        "shared_form_refusal_codes_agree",
        prop::config(256),
        &unit::whole_model_role_names(),
        |role| {
            let source = protocol_source(&format!("role {role} on M;"));
            let checker_refusal = emit(&source)
                .expect_err("the source selects a missing model package")
                .into_refused()
                .map_err(|stopped| TestCaseError::fail(format!("not typed: {stopped:?}")))?;
            let emitted = emit_with_config_model(&source).map_err(|failure| {
                TestCaseError::fail(format!("fixture package did not emit: {failure:?}"))
            })?;
            let reader_refusal = match read_checked_package(
                emitted.package().bytes(),
                CheckedPackageReadLimits::bounded(),
                emitted.evidence(),
            ) {
                CheckedPackageDispatchResult::Refused(refusal) => refusal,
                other => return Err(TestCaseError::fail(format!("reader admitted: {other:?}"))),
            };
            prop_assert_eq!(checker_refusal.code(), fsl_foundation::Code::MissingImport);
            prop_assert_eq!(
                reader_refusal.code,
                filament_contract_model::CheckedPackageRefusalCode::MissingImport
            );
            Ok(())
        },
    )
    .unwrap();
}

/// The package the strict reader admits from `emitted`'s bytes.
fn reread(emitted: &EmittedUnit) -> Result<Box<CheckedPackageV2>, TestCaseError> {
    match read(emitted) {
        CheckedPackageDispatchResult::AdmittedV2(package) => Ok(package),
        other => Err(TestCaseError::fail(format!("reader: {other:?}"))),
    }
}

/// FR-110-AC-16's strict-reader modes use a real package selecting floor `div`.
#[test]
#[trace("FR-110-AC-16", "TC-3217")]
fn floor_division_law_pair_mutations_follow_reader_admission_rules() {
    const SOURCE: &str = "language \"ix:native\" edition \"1-draft\";\nprofile v = \"filament.value.complete/v1\";\nfunction q using v(a: Int[-7,7], b: Int[1,3]): Int[-7,7] pure { a div b }\n";
    let cancel = Cancel::new();
    let identity = SourceIdentity::new("agent-ix", "fr-110-floor-law-reader");
    let limits = SpineLimits::default();
    let parsed = spine::parse(
        &ParseRequest {
            source: &identity,
            path: "floor-law.native",
            bytes: SOURCE.as_bytes(),
        },
        limits.source,
        &cancel,
    )
    .expect("parse unit")
    .into_value();
    let models = spine::select(
        &parsed,
        &fsl_semantics::model::intake::ModelPackageInput::new(),
        limits.model,
        fixture_bounds(),
        fixture_storage(),
    )
    .expect("select models")
    .into_value();
    let law = fsl_replay::admit_integer_division(
        &[fsl_replay::DefinitionRole::IntegerDivisionFloor.reference()],
        None,
    )
    .expect("admit floor law");
    let checked = spine::check(
        &parsed,
        fsl_replay::spine::UnitCheckOptions {
            integer_division: Some(law),
            ..fsl_replay::spine::UnitCheckOptions::new(
                "fr-110-floor-law-reader".into(),
                &models,
                &DependencyInput::default(),
                limits,
                fixture_bounds(),
                fixture_storage(),
            )
        },
    )
    .expect("check floor division")
    .into_value();
    let emitted = spine::package(&checked, limits.package, &cancel)
        .expect("emit package")
        .into_value();
    let floor_identity = fsl_replay::DefinitionRole::IntegerDivisionFloor.identity();
    let alternate_identity = fsl_replay::DefinitionRole::IntegerDivisionTruncating.identity();
    let unlisted_identity = "filament.value.integer-division.ceiling/v1";
    let original: serde_json::Value =
        serde_json::from_slice(emitted.package().bytes()).expect("emitted JSON");
    let floor_row = original["lock"]["definition_selections"]
        .as_array()
        .expect("definition selections")
        .iter()
        .find(|row| row["identity"] == floor_identity)
        .expect("floor law row");
    let floor_authority = floor_row["authority"]
        .as_str()
        .expect("floor law authority")
        .to_owned();

    let mut paired = original.clone();
    assert!(
        catalog_bound_mutations::replace_definition_pair(
            &mut paired,
            &floor_authority,
            floor_identity,
            &floor_authority,
            alternate_identity,
        ) >= 2,
        "lock selection and operation-law definition are changed together"
    );
    let bytes = serde_json::to_vec(&paired).expect("serialize paired mutation");
    let evidence = catalog_free_evidence(emitted.package().bytes());
    assert!(matches!(
        read_checked_package(
            emitted.package().bytes(),
            CheckedPackageReadLimits::bounded(),
            &evidence,
        ),
        CheckedPackageDispatchResult::AdmittedV2(_)
    ));
    let admitted =
        match read_checked_package(&bytes, CheckedPackageReadLimits::bounded(), &evidence) {
            CheckedPackageDispatchResult::AdmittedV2(package) => package,
            other => panic!("strict reader refused paired law mutation: {other:?}"),
        };
    let retained = admitted
        .lock()
        .definition_selections
        .iter()
        .find(|row| row.identity.as_ref() == alternate_identity)
        .expect("strict reader retains altered selection pair");
    assert_eq!(retained.authority.as_ref(), floor_authority);
    assert_eq!(retained.identity.as_ref(), alternate_identity);
    let graph = serde_json::to_value(admitted.graph()).expect("admitted graph");
    assert!(contains_pair(&graph, &floor_authority, alternate_identity));

    let mut unlisted_pair = original.clone();
    assert!(
        catalog_bound_mutations::replace_definition_pair(
            &mut unlisted_pair,
            &floor_authority,
            floor_identity,
            &floor_authority,
            unlisted_identity,
        ) >= 2,
        "the unlisted law is paired in the lock and operation"
    );
    let unlisted_bytes = serde_json::to_vec(&unlisted_pair).expect("serialize unlisted pair");
    let refusal = match read_checked_package(
        &unlisted_bytes,
        CheckedPackageReadLimits::bounded(),
        emitted.evidence(),
    ) {
        CheckedPackageDispatchResult::Refused(refusal) => refusal,
        other => panic!("catalog-bound reader admitted unlisted law: {other:?}"),
    };
    assert_eq!(
        refusal.code,
        filament_contract_model::CheckedPackageRefusalCode::InvalidPackage
    );
    assert_eq!(
        refusal.cause,
        Some(filament_contract_model::CheckedPackageRefusalCause::OperationLawMismatch)
    );
    let catalog_refusal = admit_with_catalog(
        &unlisted_bytes,
        &fsl_semantics::library::bundle::DefinitionCatalog::default(),
        fsl_package::V2ReadLimits::bounded(u64::MAX),
    )
    .expect_err("paired uncatalogued law mutation must retain its operation-law refusal");
    assert_eq!(catalog_refusal.code, fsl_foundation::Code::InvalidPackage);
    assert_eq!(
        catalog_refusal.cause,
        Some(filament_contract_model::CheckedPackageRefusalCause::OperationLawMismatch)
    );
    assert!(
        catalog_refusal
            .pointer
            .as_deref()
            .is_some_and(|path| path.ends_with("/operation/laws/0/definition")),
        "{}",
        catalog_refusal.pointer.as_deref().unwrap_or("<no pointer>")
    );

    let mut lock_only = original;
    let row = lock_only["lock"]["definition_selections"]
        .as_array_mut()
        .expect("definition selections")
        .iter_mut()
        .find(|row| row["identity"] == floor_identity)
        .expect("floor law row");
    row["identity"] = alternate_identity.into();
    let bytes = serde_json::to_vec(&lock_only).expect("serialize lock-only mutation");
    let refusal = match read_checked_package(&bytes, CheckedPackageReadLimits::bounded(), &evidence)
    {
        CheckedPackageDispatchResult::Refused(refusal) => refusal,
        other => panic!("strict reader admitted lock-only mutation: {other:?}"),
    };
    assert_eq!(
        refusal.code,
        filament_contract_model::CheckedPackageRefusalCode::InvalidPackage
    );
    assert_eq!(
        refusal.cause,
        Some(filament_contract_model::CheckedPackageRefusalCause::OperationLawUnselected)
    );
}

/// FR-110-AC-16: a catalog-bound package read locates an unknown law at its lock row.
#[test]
#[trace("FR-110-AC-16", "TC-3217")]
fn catalog_bound_package_reader_rejects_unknown_law_at_lock_row() {
    const SOURCE: &str = "language \"ix:native\" edition \"1-draft\";\nprofile v = \"filament.value.complete/v1\";\nprofile d = \"filament.value.integer-division.floor/v1\";\nfunction q using v(a: Int[-7,7], b: Int[1,3]): Int[-7,7] pure { a div b }\n";
    let emitted = emit(SOURCE).expect("emit floor law package");
    admit_with_catalog(
        emitted.package().bytes(),
        &fsl_semantics::library::bundle::DefinitionCatalog::default(),
        fsl_package::V2ReadLimits::bounded(u64::MAX),
    )
    .expect("the unchanged floor package remains admitted");
    let mut value: serde_json::Value =
        serde_json::from_slice(emitted.package().bytes()).expect("package JSON");
    let selections = value["lock"]["definition_selections"]
        .as_array_mut()
        .expect("definition selections");
    let (index, row) = selections
        .iter_mut()
        .enumerate()
        .find(|(_, row)| {
            row["identity"] == fsl_replay::DefinitionRole::IntegerDivisionFloor.identity()
        })
        .expect("floor law row");
    row["identity"] = "filament.value.integer-division.ceiling/v1".into();
    let bytes = serde_json::to_vec(&value).expect("serialize lock-only mutation");
    let refusal = admit_with_catalog(
        &bytes,
        &fsl_semantics::library::bundle::DefinitionCatalog::default(),
        fsl_package::V2ReadLimits::bounded(u64::MAX),
    )
    .expect_err("unknown law must be refused by the catalog-bound reader");
    assert_eq!(refusal.code, fsl_foundation::Code::UnknownProfile);
    assert_eq!(
        refusal.cause,
        Some(filament_contract_model::CheckedPackageRefusalCause::UnsupportedSelection)
    );
    assert_eq!(
        refusal.pointer.as_deref(),
        Some(format!("/lock/definition_selections/{index}").as_str())
    );

    let mut two_defects = value.clone();
    assert_ne!(index, 0, "the floor law follows the header selections");
    two_defects["lock"]["definition_selections"][0]["identity"] =
        "test:uncatalogued-first-row".into();
    two_defects["lock"]["definition_selections"][index]["authority"] = "another-authority".into();
    let bytes = serde_json::to_vec(&two_defects).expect("serialize two defects");
    let refusal = admit_with_catalog(
        &bytes,
        &fsl_semantics::library::bundle::DefinitionCatalog::default(),
        fsl_package::V2ReadLimits::bounded(u64::MAX),
    )
    .expect_err("the first bad definition row must win");
    assert_eq!(refusal.code, fsl_foundation::Code::UnknownProfile);
    assert_eq!(
        refusal.cause,
        Some(filament_contract_model::CheckedPackageRefusalCause::UnsupportedSelection)
    );
    assert_eq!(
        refusal.pointer.as_deref(),
        Some("/lock/definition_selections/0")
    );

    let mut wrong_authority = value.clone();
    wrong_authority["lock"]["definition_selections"][index]["authority"] =
        "another-authority".into();
    let bytes = serde_json::to_vec(&wrong_authority).expect("serialize authority mutation");
    let refusal = admit_with_catalog(
        &bytes,
        &fsl_semantics::library::bundle::DefinitionCatalog::default(),
        fsl_package::V2ReadLimits::bounded(u64::MAX),
    )
    .expect_err("unknown law authority must be refused");
    assert_eq!(refusal.code, fsl_foundation::Code::UnknownProfile);
    assert_eq!(
        refusal.cause,
        Some(filament_contract_model::CheckedPackageRefusalCause::UnsupportedSelection)
    );
    assert_eq!(
        refusal.pointer.as_deref(),
        Some(format!("/lock/definition_selections/{index}").as_str())
    );

    let mut wrong_role = value;
    wrong_role["lock"]["definition_selections"][index]["identity"] =
        fsl_semantics::value::layer::HeaderLayer::ValueComplete
            .identity()
            .into();
    let bytes = serde_json::to_vec(&wrong_role).expect("serialize layer-role mutation");
    let refusal = admit_with_catalog(
        &bytes,
        &fsl_semantics::library::bundle::DefinitionCatalog::default(),
        fsl_package::V2ReadLimits::bounded(u64::MAX),
    )
    .expect_err("layer identity in a law row must be refused");
    assert_eq!(refusal.code, fsl_foundation::Code::UnknownProfile);
    assert_eq!(
        refusal.cause,
        Some(filament_contract_model::CheckedPackageRefusalCause::WrongSelectionRole)
    );
    assert_eq!(
        refusal.pointer.as_deref(),
        Some(format!("/lock/definition_selections/{index}").as_str())
    );
}

fn contains_pair(value: &serde_json::Value, authority: &str, identity: &str) -> bool {
    match value {
        serde_json::Value::Object(object) => {
            (object.get("authority").and_then(serde_json::Value::as_str) == Some(authority)
                && object.get("identity").and_then(serde_json::Value::as_str) == Some(identity))
                || object
                    .values()
                    .any(|child| contains_pair(child, authority, identity))
        }
        serde_json::Value::Array(values) => values
            .iter()
            .any(|child| contains_pair(child, authority, identity)),
        _ => false,
    }
}

fn operation_law_contains_pair(value: &serde_json::Value, authority: &str, identity: &str) -> bool {
    match value {
        serde_json::Value::Object(object) => {
            let operation_law_matches = object
                .get("operation")
                .and_then(|operation| operation.get("laws"))
                .is_some_and(|laws| contains_pair(laws, authority, identity));
            operation_law_matches
                || object
                    .values()
                    .any(|child| operation_law_contains_pair(child, authority, identity))
        }
        serde_json::Value::Array(values) => values
            .iter()
            .any(|child| operation_law_contains_pair(child, authority, identity)),
        _ => false,
    }
}

/// Provenance: QSL-2062 P3. Emitting the same unit twice gives the same bytes and artifact
/// identity, and reading those bytes back through the strict reader (three reads: each
/// emission once, the first again) gives the same admitted package: its name is the one the
/// checker was given and its whole read-back value is equal.
#[test]
fn emitted_package_reread_has_the_same_identity() {
    prop::run(
        "emitted_package_reread_has_the_same_identity",
        prop::config(256),
        &unit::package_units(),
        |input| {
            let source = input.source();
            let first =
                emit(&source).map_err(|e| TestCaseError::fail(format!("{e:?}\n{source}")))?;
            let second =
                emit(&source).map_err(|e| TestCaseError::fail(format!("{e:?}\n{source}")))?;
            prop_assert_eq!(first.package().bytes(), second.package().bytes());
            prop_assert_eq!(
                format!("{:?}", first.emission().artifact_identity()),
                format!("{:?}", second.emission().artifact_identity())
            );
            let (a, b, again) = (reread(&first)?, reread(&second)?, reread(&first)?);
            prop_assert_eq!(a.name(), "emit-admit", "{}", source);
            prop_assert_eq!(a.name(), b.name());
            prop_assert_eq!(a.node_kinds(), b.node_kinds());
            prop_assert_eq!(format!("{a:?}"), format!("{b:?}"), "{}", source);
            prop_assert_eq!(format!("{a:?}"), format!("{again:?}"), "{}", source);
            Ok(())
        },
    )
    .unwrap();
}

/// Provenance: QSL-2062 P2 (value forms). For a unit the checker refuses, nothing is emitted
/// and the refusal carries a catalog code; the strict reader is never reached with it.
#[test]
fn refused_units_are_not_emitted() {
    prop::run(
        "refused_units_are_not_emitted",
        prop::config(256),
        &near_miss::near_misses(),
        |input| match emit(&input.source) {
            Ok(_) => Err(TestCaseError::fail(format!(
                "emitted a refused unit:\n{}",
                input.source
            ))),
            Err(failure) => {
                let refusal = failure.into_refused().map_err(|stopped| {
                    TestCaseError::fail(format!("not a typed refusal: {stopped:?}"))
                })?;
                prop_assert_eq!(refusal.code().as_str(), input.code);
                Ok(())
            }
        },
    )
    .unwrap();
}

/// Provenance: QSL-2062 negative. A package with one byte changed is refused by the strict
/// reader, or admitted as the very same package. The corruption adds one to a byte at 64
/// evenly spaced positions of a generated unit's package; a corrupted package the reader
/// admits must read back equal to the original (the change was not semantic). A corrupted
/// package that is admitted and differs is a defect: the reader would accept a package other
/// than the one emitted. "Equal" is the `Debug` of the admitted package, which may omit fields
/// the reader keeps opaque: the admitted-although-corrupted positions are printed so that the
/// bytes can be judged (including source-map region ends, which the reader does not
/// cross-check).
#[test]
fn corrupted_package_is_refused() {
    let source = unit::package_units()
        .new_tree(&mut proptest::test_runner::TestRunner::new(prop::config(1)))
        .unwrap();
    let source = proptest::strategy::ValueTree::current(&source).source();
    let emitted = emit(&source).expect("emits");
    let bytes = emitted.package().bytes().to_vec();
    let original = format!(
        "{:?}",
        reread(&emitted).expect("the emitted package is admitted")
    );
    let (mut refused, mut same) = (0, 0);
    let mut different = Vec::new();
    for at in (0..bytes.len()).step_by((bytes.len() / 64).max(1)) {
        let mut corrupt = bytes.clone();
        corrupt[at] = corrupt[at].wrapping_add(1);
        match read_checked_package(
            &corrupt,
            CheckedPackageReadLimits::bounded(),
            emitted.evidence(),
        ) {
            CheckedPackageDispatchResult::AdmittedV2(package) => {
                if format!("{package:?}") == original {
                    same += 1;
                    eprintln!(
                        "admitted although corrupted, reads back equal, at {at}: {:?} -> {:?} in {:?}",
                        bytes[at] as char,
                        corrupt[at] as char,
                        String::from_utf8_lossy(
                            &bytes[at.saturating_sub(40)..(at + 40).min(bytes.len())]
                        )
                    );
                } else {
                    different.push((at, corrupt));
                }
            }
            _ => refused += 1,
        }
    }
    eprintln!(
        "corrupted packages: {refused} refused, {same} admitted unchanged, {} admitted different",
        different.len()
    );
    assert!(refused > 0, "no corruption was refused");
    assert!(
        different.is_empty(),
        "the reader admitted a different package for a corrupted input at byte {:?}:\n{}",
        different.first().map(|(at, _)| at),
        different
            .first()
            .map(|(_, bytes)| String::from_utf8_lossy(bytes).into_owned())
            .unwrap_or_default()
    );
    // QSL-2947: a changed source-map region end is INTENTIONALLY admitted by the strict
    // reader. contract-ir FR-038 (#1149) makes source-map rows retained package data: the
    // reader checks their wire shape and joins but SHALL NOT claim a region is the exact
    // span of the named syntax, because the package does not carry the source bytes; the
    // emitter verifies regions (FSpec FR-203). The admitted package does retain the changed
    // end, so `Debug` equality hides it: the retained ends are compared here. Positions are
    // located by content, not by offset.
    let ends_of = |package: &CheckedPackageV2| -> Vec<u64> {
        package
            .source_map()
            .iter()
            .flat_map(|entry| entry.regions.iter().map(|region| region.end))
            .collect()
    };
    let original_ends = match read_checked_package(
        &bytes,
        CheckedPackageReadLimits::bounded(),
        emitted.evidence(),
    ) {
        CheckedPackageDispatchResult::AdmittedV2(package) => ends_of(&package),
        _ => panic!("the emitted package is admitted"),
    };
    let text = String::from_utf8_lossy(&bytes).into_owned();
    let map_at = text
        .find("\"source_map\"")
        .expect("the emitted package carries a source map");
    let mut admitted_with_changed_end = 0;
    for (found, _) in text[map_at..].match_indices("\"end\":") {
        let mut digit = map_at + found + "\"end\":".len();
        if !bytes[digit].is_ascii_digit() {
            continue;
        }
        while bytes[digit + 1].is_ascii_digit() {
            digit += 1;
        }
        let mut corrupt = bytes.clone();
        corrupt[digit] = if corrupt[digit] == b'9' {
            b'8'
        } else {
            corrupt[digit] + 1
        };
        if let CheckedPackageDispatchResult::AdmittedV2(package) = read_checked_package(
            &corrupt,
            CheckedPackageReadLimits::bounded(),
            emitted.evidence(),
        ) {
            assert_ne!(
                ends_of(&package),
                original_ends,
                "an admitted source-map end change at byte {digit} is retained"
            );
            admitted_with_changed_end += 1;
        }
    }
    assert!(
        admitted_with_changed_end > 0,
        "FR-038: a changed source-map region end is admitted and retained"
    );
    // This binds only the catalog-free reader clause of FR-110-AC-16. Catalog-bound
    // checked-package and replay/run/analyze request cases are tracked by QSL-3131.
    // The reader admits the row without resolving either string and retains both.
    let mut altered: serde_json::Value = serde_json::from_slice(&bytes).expect("emitted JSON");
    let selections = altered["lock"]["definition_selections"]
        .as_array()
        .expect("definition selections");
    let selection_index = selections
        .iter()
        .position(|row| {
            let authority = row["authority"].as_str().expect("selection authority");
            let identity = row["identity"].as_str().expect("selection identity");
            !operation_law_contains_pair(&altered, authority, identity)
        })
        .expect("the generated package has a definition selection with no operation law");
    let row = &altered["lock"]["definition_selections"][selection_index];
    let original_authority = row["authority"].as_str().unwrap().to_owned();
    let original_identity = row["identity"].as_str().unwrap().to_owned();
    assert!(!operation_law_contains_pair(
        &altered,
        &original_authority,
        &original_identity
    ));
    let expected_authority = "qsl-2947-reader-authority";
    let expected_identity = "qsl-2947-reader-unknown-definition";
    let row = &mut altered["lock"]["definition_selections"][selection_index];
    row["authority"] = expected_authority.into();
    row["identity"] = expected_identity.into();
    let altered = serde_json::to_vec(&altered).expect("serialize altered package");
    let admitted = match read_checked_package(
        &altered,
        CheckedPackageReadLimits::bounded(),
        emitted.evidence(),
    ) {
        CheckedPackageDispatchResult::AdmittedV2(package) => package,
        other => panic!("catalog-free reader refuses altered definition row: {other:?}"),
    };
    let retained = admitted
        .lock()
        .definition_selections
        .first()
        .expect("admitted package retains the definition row");
    assert_eq!(retained.authority.as_ref(), expected_authority);
    assert_eq!(retained.identity.as_ref(), expected_identity);
    // Truncation is always refused.
    assert!(!matches!(
        read_checked_package(
            &bytes[..bytes.len() / 2],
            CheckedPackageReadLimits::bounded(),
            emitted.evidence()
        ),
        CheckedPackageDispatchResult::AdmittedV2(_)
    ));
}
