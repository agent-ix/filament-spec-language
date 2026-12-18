// SPDX-License-Identifier: AGPL-3.0-or-later

use super::*;
use filament_contract_model::{
    CheckedPackageRefusalCause, CheckedPackageRefusalCode, CheckedPackageV2ReadResult,
};
use fsl_foundation::diagnostic::StageFailure;
use fsl_foundation::Setting;

/// FSL's versioned I2 entry and the underlying Contract IR reader see the
/// same authenticated artifact, including the policy in the persisted lock.
#[trace("FSpec-FR-322-AC-684")]
#[test]
fn accounting_policy_round_trips_and_preserves_independent_limits() {
    let (_, package) = package_from_text("function p using v(x: Integer): Integer pure { x + 1 }");
    let limits = ceiling();
    let legacy = crate::emit(&package, &crate::EmitRequest::new(limits)).unwrap();
    let successor = crate::emit(
        &package,
        &crate::EmitRequest::new(limits).accounting_policy(AccountingPolicy::V2),
    )
    .unwrap();
    let legacy_again = crate::emit(
        &package,
        &crate::EmitRequest::new(limits).accounting_policy(AccountingPolicy::V1),
    )
    .unwrap();
    assert_eq!(legacy.package().bytes(), legacy_again.package().bytes());
    assert_ne!(legacy.package().identity(), successor.package().identity());
    let old_wire = raw_wire(&legacy);
    let new_wire = raw_wire(&successor);
    assert_eq!(old_wire["contract_version"], "filament.checked-package/v2");
    assert!(old_wire.get("accounting_policy").is_none());
    assert_eq!(new_wire["contract_version"], "filament.checked-package/v3");
    assert_eq!(
        new_wire["accounting_policy"],
        AccountingPolicy::V2.identity()
    );
    assert_eq!(old_wire["semantic_graph"], new_wire["semantic_graph"]);
    assert_eq!(
        new_wire["lock"],
        serde_json::to_value(&successor.package().identity().lock).unwrap()
    );
    let selections = new_wire["lock"]["profile_selections"].as_array().unwrap();
    let rows = selections
        .iter()
        .filter(|row| row["role"] == "execution_accounting")
        .collect::<Vec<_>>();
    assert_eq!(
        rows,
        [&json!({
            "role": "execution_accounting",
            "definition": { "authority": "agent-ix", "identity": AccountingPolicy::V2.identity() },
        })]
    );

    for (emission, policy) in [
        (&legacy, AccountingPolicy::V1),
        (&successor, AccountingPolicy::V2),
    ] {
        let bytes = emission.package().bytes();
        let exact = V2ReadLimits::fixture().with_artifact_bytes(bytes.len());
        let fsl_read = |limits| {
            crate::read::read_versioned_checked_package_at(
                bytes,
                LibraryName::new(emission.package().name()).unwrap(),
                emission.artifact_identity().clone(),
                limits,
                emission.evidence(),
            )
            .map(fsl_foundation::diagnostic::Staged::into_value)
        };
        let admitted = fsl_read(exact).unwrap();
        assert_eq!(admitted.accounting_policy(), policy);
        assert_eq!(admitted.effective_limits, exact);
        let CheckedPackageV2ReadResult::Admitted(ir) =
            CheckedPackageV2::read_versioned(bytes, exact.for_ir(), emission.evidence())
        else {
            panic!("the same checked package must admit directly in Contract IR");
        };
        assert_eq!(ir.as_ref(), admitted.admitted.as_ref());
        assert_eq!(ir.accounting_policy(), policy.identity());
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
    }

    let legacy_reader = crate::read::read_checked_package_v2_at(
        successor.package().bytes(),
        LibraryName::new(successor.package().name()).unwrap(),
        successor.artifact_identity().clone(),
        V2ReadLimits::fixture(),
        successor.evidence(),
    );
    assert!(matches!(
        legacy_reader,
        Err(StageFailure::Refused(
            crate::V2ReadRefusal::UnsupportedVersion { .. }
        ))
    ));
}

#[trace("FSpec-FR-322-AC-684")]
#[test]
fn accounting_policy_refuses_malformed_and_unknown_package_bindings() {
    let (_, package) = package_from_text("function p using v(x: Integer): Integer pure { x + 1 }");
    let successor = crate::emit(
        &package,
        &crate::EmitRequest::new(ceiling()).accounting_policy(AccountingPolicy::V2),
    )
    .unwrap();
    let known_good = raw_wire(&successor);
    let cases = [
        ("missing", None, CheckedPackageRefusalCause::MissingMember),
        (
            "unknown",
            Some(json!("filament.value.accounting/v99")),
            CheckedPackageRefusalCause::UnsupportedSelection,
        ),
        (
            "conflicting",
            Some(json!(AccountingPolicy::V1.identity())),
            CheckedPackageRefusalCause::InvalidValue,
        ),
    ];
    for (label, value, cause) in cases {
        let mut wire = known_good.clone();
        if let Some(value) = value {
            wire["accounting_policy"] = value;
        } else {
            wire.as_object_mut().unwrap().remove("accounting_policy");
        }
        let bytes = wire_bytes(&wire).unwrap();
        let read = crate::read::read_versioned_checked_package_at(
            &bytes,
            library(),
            successor.artifact_identity().clone(),
            V2ReadLimits::fixture(),
            successor.evidence(),
        );
        let Err(StageFailure::Refused(refusal)) = read else {
            panic!("{label} accounting policy must be refused at intake: {read:?}");
        };
        let crate::V2ReadRefusal::Envelope { refusal: ir, .. } = &refusal else {
            panic!("retain the strict reader's accounting refusal: {refusal:?}");
        };
        assert_eq!(ir.cause, Some(cause), "{label} accounting policy");
        let Some(fsl_foundation::diagnostic::Locus::Artifact { pointer, .. }) = refusal.locus()
        else {
            panic!("{label} accounting policy has an artifact locus: {refusal:?}");
        };
        assert_eq!(
            pointer.as_str(),
            "/accounting_policy",
            "{label} accounting policy"
        );
    }
}

#[trace("FSpec-FR-322-AC-684")]
#[test]
fn accounting_policy_refuses_mixed_dependencies_before_admission() {
    let dependency_name = "test/accounting";
    let (_, root_source) =
        package_from_text("function p using v(x: Integer): Integer pure { x + 1 }");
    let root_graph = root_source.checker_record();
    let linked = crate::link_with_accounting_policy(
        root_graph.clone(),
        vec![import(dependency_name, dependency(dependency_name))],
        ceiling(),
        AccountingPolicy::V2,
    )
    .unwrap();
    let root = crate::emit(&linked, &crate::EmitRequest::new(ceiling())).unwrap();
    assert_eq!(root.package().accounting_policy(), AccountingPolicy::V2);
    let v2_child = crate::dependency_emission(&linked, &lib(dependency_name)).unwrap();
    let legacy = crate::link_with(
        root_graph.clone(),
        vec![import(dependency_name, dependency(dependency_name))],
        ceiling(),
    )
    .unwrap();
    let legacy_root = crate::emit(&legacy, &crate::EmitRequest::new(ceiling())).unwrap();
    let dependency_id = lib(dependency_name);
    let v1_child = crate::dependency_emission(&legacy, &dependency_id).unwrap();
    let models = fsl_semantics::model::intake::ModelPackageInput::new();
    for (source, root, policy) in [
        (&linked, &root, AccountingPolicy::V2),
        (&legacy, &legacy_root, AccountingPolicy::V1),
    ] {
        let mut admitted = crate::read::AdmittedPackages::default();
        crate::read_versioned_import_view(
            source,
            root,
            library(),
            &models,
            &mut admitted,
            V2ReadLimits::fixture(),
            ceiling(),
        )
        .expect("the reader admits the actual linked root and dependency");
        for identity in [library(), dependency_id.clone()] {
            let package = admitted.package(&identity).expect("closure package");
            assert_eq!(package.accounting_policy(), policy.identity());
        }
    }
    let legacy_read = crate::read_import_view(
        &linked,
        &root,
        library(),
        &models,
        &mut crate::read::AdmittedPackages::default(),
        V2ReadLimits::fixture(),
        ceiling(),
    );
    let Err(crate::ImportViewRefusal::Read { refusal, .. }) = legacy_read else {
        panic!("the legacy import view must refuse a successor package");
    };
    assert!(matches!(
        *refusal,
        StageFailure::Refused(crate::V2ReadRefusal::UnsupportedVersion { .. })
    ));

    for (parent, child) in [(&root, v1_child), (&legacy_root, v2_child)] {
        let closure = fsl_package_base::ClosureProvision::new(
            BTreeMap::from([(dependency_id.clone(), child.clone())]),
            parent.evidence().clone(),
        );
        let mut admitted = crate::read::AdmittedPackages::default();
        let result = crate::read::read_versioned_import_view(
            parent.package(),
            parent.artifact_identity().clone(),
            library(),
            &models,
            &mut admitted,
            V2ReadLimits::fixture(),
            &closure,
        );
        let Err(crate::ImportViewRefusal::Read { refusal, .. }) = result else {
            panic!("the individually valid dependency must be refused under the other policy");
        };
        let StageFailure::Refused(crate::V2ReadRefusal::Envelope { refusal, .. }) = *refusal else {
            panic!("expected the strict reader's typed dependency refusal");
        };
        assert_eq!(refusal.code, CheckedPackageRefusalCode::InvalidPackage);
        assert_eq!(
            refusal.cause,
            Some(CheckedPackageRefusalCause::ConflictingDefinition)
        );
        assert_eq!(
            refusal
                .loci
                .first()
                .and_then(|locus| locus.path.as_ref())
                .map(|path| path.as_str()),
            Some("/lock/dependency_selections/0")
        );
        assert!(admitted.package(&library()).is_none());
        assert!(admitted.package(&dependency_id).is_none());
    }
    assert!(matches!(
        crate::emit(
            &linked,
            &crate::EmitRequest::new(ceiling()).accounting_policy(AccountingPolicy::V1),
        ),
        Err(EmitRefusal::AccountingPolicyMismatch { .. })
    ));
}

#[trace("FSpec-FR-322-AC-684")]
#[test]
fn accounting_policy_source_cache_preserves_clock_provenance_and_ignores_other_policy_history() {
    use super::temporal_clause::{check_graph, declared, unit, EVENT};
    use filament_contract_model::ClockConfiguration;

    let child_graph = check_graph(&unit(
        EVENT,
        &declared("Bound", "eventually[0,1] holds(c.versionNumber = 2)"),
    ));
    let child_id = lib(child_graph.checked().package_name());
    let parent_source = dependency("test/accounting-parent");
    let parent_graph = parent_source.checker_record();
    let clause = &child_graph.checked().temporal_clauses()[0];
    let clock = |authority: &str| {
        temporal_clock_selection(
            child_graph.source().clone(),
            temporal_span(&child_graph, clause),
            ClockConfiguration::EventPosition {
                sequence_authority: authority.into(),
            },
        )
    };
    let first_clock = [clock("first-events")];
    let second_clock = [clock("second-events")];
    let link = |child: &Arc<CheckedPackage>, policy| {
        let imports = vec![Import {
            identity: child_id.clone(),
            package: Arc::clone(child),
        }];
        match policy {
            AccountingPolicy::V1 => crate::link_with(parent_graph.clone(), imports, ceiling()),
            AccountingPolicy::V2 => {
                crate::link_with_accounting_policy(parent_graph.clone(), imports, ceiling(), policy)
            }
        }
    };
    for (first, second) in [
        (AccountingPolicy::V1, AccountingPolicy::V2),
        (AccountingPolicy::V2, AccountingPolicy::V1),
    ] {
        let child = Arc::new(CheckedPackage::link(child_graph.clone()));
        let first_emission = crate::emit(
            &child,
            &crate::EmitRequest::new(ceiling())
                .accounting_policy(first)
                .selections(&first_clock)
                .dependency(),
        )
        .unwrap();
        let parent = link(&child, second).expect("fresh source can emit under the other policy");
        let reemitted = crate::dependency_emission(&parent, &child_id).unwrap();
        assert_eq!(reemitted.package().accounting_policy(), second);
        assert_eq!(
            reemitted.temporal_rows().bindings(),
            first_emission.temporal_rows().bindings()
        );
        let second_emission = crate::emit(
            &child,
            &crate::EmitRequest::new(ceiling())
                .accounting_policy(second)
                .selections(&second_clock)
                .dependency(),
        )
        .unwrap();
        assert_ne!(
            first_emission.temporal_rows().bindings(),
            second_emission.temporal_rows().bindings()
        );
        for (policy, expected) in [(first, &first_emission), (second, &second_emission)] {
            let parent = link(&child, policy).unwrap();
            let reused = crate::dependency_emission(&parent, &child_id).unwrap();
            assert!(reused.package().same_output(expected.package()));
        }

        let bound_child = Arc::new(
            crate::link_with_accounting_policy(child_graph.clone(), Vec::new(), ceiling(), first)
                .unwrap(),
        );
        let refusal = link(&bound_child, second).unwrap_err();
        assert_eq!(refusal.cause(), Some("accounting-policy-mismatch"));
    }
}
