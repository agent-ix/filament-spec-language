// SPDX-License-Identifier: AGPL-3.0-or-later

use super::*;
use filament_contract_model::{
    CheckedPackageLimit, CheckedPackageReadResult, CheckedPackageRefusalCause, ACCOUNTING_IDENTITY,
    CHECKED_PACKAGE,
};
use fsl_foundation::diagnostic::StageFailure;
use fsl_foundation::Setting;

/// Both readers admit the sole accounting-bound format under their own
/// artifact-byte ceilings.
#[trace("FR-096-AC-10", "FR-096-AC-26", "FR-096-AC-28", "FR-096-AC-33")]
#[test]
fn accounting_identity_round_trips_and_preserves_independent_limits() {
    let (_, package) = package_from_text("function p using v(x: Integer): Integer pure { x + 1 }");
    let emission = crate::emit(&package, &crate::EmitRequest::new(ceiling())).unwrap();
    let wire = raw_wire(&emission);
    assert_eq!(wire["contract_version"], CHECKED_PACKAGE);
    assert_eq!(wire["accounting_identity"], ACCOUNTING_IDENTITY);
    assert!(wire.get("accounting_policy").is_none());
    assert_eq!(
        wire["lock"],
        serde_json::to_value(&emission.package().identity().lock).unwrap()
    );
    assert_eq!(wire["lock"]["profile_selections"], json!([]));
    assert!(!wire["lock"].to_string().contains("filament.value.accounting/"));
    let bytes = emission.package().bytes();
    let exact = V2ReadLimits::fixture().with_artifact_bytes(bytes.len());
    let fsl_read = |limits| {
        crate::read::read_checked_package_at(
            bytes,
            LibraryName::new(emission.package().name()).unwrap(),
            emission.artifact_identity().clone(),
            limits,
            emission.evidence(),
        )
        .map(fsl_foundation::diagnostic::Staged::into_value)
    };
    let admitted = fsl_read(exact).unwrap();
    assert_eq!(admitted.accounting_identity(), ACCOUNTING_IDENTITY);
    assert_eq!(admitted.effective_limits, exact);
    let CheckedPackageReadResult::Admitted(ir) =
        filament_contract_model::CheckedPackage::read(bytes, exact.for_ir(), emission.evidence())
    else {
        panic!("the same package must admit directly in Contract IR");
    };
    assert_eq!(ir.as_ref(), admitted.admitted.as_ref());
    assert_eq!(ir.accounting_identity(), ACCOUNTING_IDENTITY);
    assert_eq!(ir.lock(), &emission.package().identity().lock);
    let StageFailure::Limit(stop) =
        fsl_read(exact.with_artifact_bytes(bytes.len() - 1)).unwrap_err()
    else {
        panic!("one byte short must reach the input ceiling");
    };
    assert_eq!(stop.setting(), Setting::I2InputBytes);
    assert_eq!(
        stop.configured_bound(),
        u64::try_from(bytes.len() - 1).unwrap()
    );
    assert_eq!(stop.actual(), u128::try_from(bytes.len()).unwrap());
    let short = exact.with_artifact_bytes(bytes.len() - 1);
    let CheckedPackageReadResult::Incomplete(ir_stop) =
        filament_contract_model::CheckedPackage::read(bytes, short.for_ir(), emission.evidence())
    else {
        panic!("Contract IR must enforce the same byte ceiling before decoding");
    };
    assert_eq!(ir_stop.limit_kind, CheckedPackageLimit::Bytes);
    assert_eq!(ir_stop.limit, u64::try_from(bytes.len() - 1).unwrap());
    assert_eq!(ir_stop.consumed, u64::try_from(bytes.len()).unwrap());
    assert!(ir_stop.path.is_none());
}

#[trace("FR-096-AC-29")]
#[test]
fn accounting_identity_refuses_invalid_package_bindings() {
    let (_, package) = package_from_text("function p using v(x: Integer): Integer pure { x + 1 }");
    let emission = crate::emit(&package, &crate::EmitRequest::new(ceiling())).unwrap();
    let known_good = raw_wire(&emission);
    let cases = [
        ("missing", None, CheckedPackageRefusalCause::MissingMember),
        (
            "foreign",
            Some(json!("filament.value.accounting/v99")),
            CheckedPackageRefusalCause::InvalidValue,
        ),
        (
            "wrong kind",
            Some(json!(42)),
            CheckedPackageRefusalCause::WrongValueKind,
        ),
    ];
    for (label, value, cause) in cases {
        let mut wire = known_good.clone();
        if let Some(value) = value {
            wire["accounting_identity"] = value;
        } else {
            wire.as_object_mut().unwrap().remove("accounting_identity");
        }
        let bytes = wire_bytes(&wire).unwrap();
        let read = crate::read::read_checked_package_at(
            &bytes,
            library(),
            emission.artifact_identity().clone(),
            V2ReadLimits::fixture(),
            emission.evidence(),
        );
        let Err(StageFailure::Refused(refusal)) = read else {
            panic!("{label} accounting binding must be refused at intake: {read:?}");
        };
        let crate::V2ReadRefusal::Envelope { refusal: ir, .. } = &refusal else {
            panic!("retain the strict reader's binding refusal: {refusal:?}");
        };
        assert_eq!(ir.cause, Some(cause), "{label} accounting binding");
        let Some(fsl_foundation::diagnostic::Locus::Artifact { pointer, .. }) = refusal.locus()
        else {
            panic!("{label} accounting binding has an artifact locus: {refusal:?}");
        };
        assert_eq!(pointer.as_str(), "/accounting_identity");
    }
}

#[trace("FR-096-AC-31")]
#[test]
fn accounting_identity_refuses_a_lock_selection_even_when_the_root_agrees() {
    let (_, package) = package_from_text("function p using v(x: Integer): Integer pure { x + 1 }");
    let emission = crate::emit(&package, &crate::EmitRequest::new(ceiling())).unwrap();
    let mut wire = raw_wire(&emission);
    assert_eq!(wire["accounting_identity"], ACCOUNTING_IDENTITY);
    assert_eq!(wire["lock"]["profile_selections"], json!([]));
    wire["lock"]["profile_selections"] = json!([{
        "role": "execution_accounting",
        "definition": {"authority": "agent-ix", "identity": ACCOUNTING_IDENTITY},
    }]);
    let bytes = wire_bytes(&wire).unwrap();
    let Err(StageFailure::Refused(refusal)) = crate::read::read_checked_package_at(
        &bytes,
        library(),
        emission.artifact_identity().clone(),
        V2ReadLimits::fixture(),
        emission.evidence(),
    ) else {
        panic!("the retired lock role must refuse even with a valid root identity");
    };
    let crate::V2ReadRefusal::Envelope { refusal: ir, .. } = &refusal else {
        panic!("retain the strict reader's refusal: {refusal:?}");
    };
    assert_eq!(
        ir.code,
        filament_contract_model::CheckedPackageRefusalCode::MalformedWire
    );
    let Some(fsl_foundation::diagnostic::Locus::Artifact { pointer, .. }) = refusal.locus() else {
        panic!("the invalid lock role has an artifact locus: {refusal:?}");
    };
    assert_eq!(pointer.as_str(), "/lock/profile_selections/0/role");
}

#[trace("FR-096-AC-34", "FR-096-AC-35", "FR-096-AC-36")]
#[test]
fn accounting_identity_refuses_lock_definition_bindings() {
    use filament_contract_model::CheckedPackageRefusalCode as Code;

    let (_, package) = package_from_text("function p using v(x: Integer): Integer pure { x + 1 }");
    let emission = crate::emit(&package, &crate::EmitRequest::new(ceiling())).unwrap();
    let known_good = raw_wire(&emission);
    for identity in [
        "filament.value.accounting/v1",
        ACCOUNTING_IDENTITY,
        "filament.value.accounting/v99",
    ] {
        let definition = json!({"authority": "agent-ix", "identity": identity});
        let mut generic = known_good.clone();
        let definitions = generic["lock"]["definition_selections"]
            .as_array_mut()
            .unwrap();
        let generic_at = format!("/lock/definition_selections/{}/identity", definitions.len());
        definitions.push(definition.clone());
        let mut edition = known_good.clone();
        edition["lock"]["edition"]["definition"] = definition.clone();
        let mut profile = known_good.clone();
        profile["lock"]["profile_selections"] =
            json!([{"role": "profile", "definition": definition.clone()}]);
        let mut assurance = known_good.clone();
        assurance["lock"]["profile_selections"] =
            json!([{"role": "assurance_profile", "definition": definition}]);
        for (wire, expected_at) in [
            (generic, generic_at.as_str()),
            (edition, "/lock/edition/definition/identity"),
            (profile, "/lock/profile_selections/0/definition/identity"),
            (assurance, "/lock/profile_selections/0/definition/identity"),
        ] {
            let bytes = wire_bytes(&wire).unwrap();
            let Err(StageFailure::Refused(refusal)) = crate::read::read_checked_package_at(
                &bytes,
                library(),
                emission.artifact_identity().clone(),
                V2ReadLimits::fixture(),
                emission.evidence(),
            ) else {
                panic!("the accounting definition {identity} must refuse at {expected_at}");
            };
            let crate::V2ReadRefusal::Envelope { refusal: ir, .. } = &refusal else {
                panic!("retain the strict reader's refusal: {refusal:?}");
            };
            assert_eq!(ir.code, Code::MalformedWire);
            assert_eq!(ir.cause, Some(CheckedPackageRefusalCause::InvalidValue));
            let Some(fsl_foundation::diagnostic::Locus::Artifact { pointer, .. }) = refusal.locus()
            else {
                panic!("the invalid definition has an artifact locus: {refusal:?}");
            };
            assert_eq!(pointer.as_str(), expected_at);
        }
    }
}

#[trace("FR-096-AC-29", "FR-096-AC-32")]
#[test]
fn accounting_identity_refuses_the_retired_root_member() {
    use filament_contract_model::CheckedPackageRefusalCode as Code;

    let (_, package) = package_from_text("function p using v(x: Integer): Integer pure { x + 1 }");
    let emission = crate::emit(&package, &crate::EmitRequest::new(ceiling())).unwrap();
    let mut with_old_member = raw_wire(&emission);
    assert_eq!(with_old_member["accounting_identity"], ACCOUNTING_IDENTITY);
    with_old_member["accounting_policy"] = json!(ACCOUNTING_IDENTITY);
    let mut old_member_only = with_old_member.clone();
    old_member_only
        .as_object_mut()
        .unwrap()
        .remove("accounting_identity");
    for (wire, code, cause, pointer) in [
        (
            with_old_member,
            Code::UnknownMember,
            None,
            "/accounting_policy",
        ),
        (
            old_member_only,
            Code::MalformedWire,
            Some(CheckedPackageRefusalCause::MissingMember),
            "/accounting_identity",
        ),
    ] {
        let bytes = wire_bytes(&wire).unwrap();
        let Err(StageFailure::Refused(refusal)) = crate::read::read_checked_package_at(
            &bytes,
            library(),
            emission.artifact_identity().clone(),
            V2ReadLimits::fixture(),
            emission.evidence(),
        ) else {
            panic!("the retired root member must refuse at {pointer}");
        };
        let crate::V2ReadRefusal::Envelope { refusal: ir, .. } = &refusal else {
            panic!("retain the strict reader's refusal: {refusal:?}");
        };
        assert_eq!(ir.code, code);
        assert_eq!(ir.cause, cause);
        let Some(fsl_foundation::diagnostic::Locus::Artifact {
            pointer: actual, ..
        }) = refusal.locus()
        else {
            panic!("the retired root member has an artifact locus: {refusal:?}");
        };
        assert_eq!(actual.as_str(), pointer);
    }
}

#[trace("FR-096-AC-30")]
#[test]
fn accounting_identity_refuses_invalid_dependencies_before_admission() {
    let first_dependency_name = "test/accounting-a";
    let dependency_name = "test/accounting-b";
    let (_, root_source) =
        package_from_text("function p using v(x: Integer): Integer pure { x + 1 }");
    let linked = crate::link_with(
        root_source.checker_record().clone(),
        vec![
            import(first_dependency_name, dependency(first_dependency_name)),
            import(dependency_name, dependency(dependency_name)),
        ],
        ceiling(),
    )
    .unwrap();
    let root = crate::emit(&linked, &crate::EmitRequest::new(ceiling())).unwrap();
    let first_id = lib(first_dependency_name);
    let dependency_id = lib(dependency_name);
    let first = crate::dependency_emission(&linked, &first_id).unwrap();
    let child = crate::dependency_emission(&linked, &dependency_id).unwrap();
    let models = fsl_semantics::model::intake::ModelPackageInput::new();
    let mut admitted = crate::read::AdmittedPackages::default();
    crate::read_import_view(
        &linked,
        &root,
        library(),
        &models,
        &mut admitted,
        V2ReadLimits::fixture(),
        ceiling(),
    )
    .expect("the reader admits the actual linked root and dependency");
    for identity in [library(), first_id.clone(), dependency_id.clone()] {
        let package = admitted.package(&identity).expect("closure package");
        assert_eq!(package.accounting_identity(), ACCOUNTING_IDENTITY);
    }

    for (member, value) in [
        ("contract_version", "filament.checked-package/v2"),
        ("accounting_identity", "filament.value.accounting/v99"),
    ] {
        let mut wire = raw_wire(child);
        wire[member] = json!(value);
        let invalid_child = child.clone().with_package_bytes(wire_bytes(&wire).unwrap());
        let closure = fsl_package_base::ClosureProvision::new(
            BTreeMap::from([
                (first_id.clone(), first.clone()),
                (dependency_id.clone(), invalid_child),
            ]),
            root.evidence().clone(),
        );
        let mut admitted = crate::read::AdmittedPackages::default();
        let result = crate::read::read_import_view(
            root.package(),
            root.artifact_identity().clone(),
            library(),
            &models,
            &mut admitted,
            V2ReadLimits::fixture(),
            &closure,
        );
        let Err(crate::ImportViewRefusal::Read { package, refusal }) = result else {
            panic!("invalid dependency must refuse: {result:?}");
        };
        assert_eq!(package, dependency_id);
        let StageFailure::Refused(refusal) = *refusal else {
            panic!("expected typed refusal");
        };
        let Some(fsl_foundation::diagnostic::Locus::Artifact { pointer, .. }) = refusal.locus()
        else {
            panic!("the invalid binding has an artifact locus");
        };
        assert_eq!(pointer.as_str(), format!("/{member}"));
        assert!(admitted.package(&library()).is_none());
        assert!(admitted.package(&first_id).is_none());
        assert!(admitted.package(&dependency_id).is_none());
    }
}
