// SPDX-License-Identifier: AGPL-3.0-or-later
use std::collections::BTreeMap;
use std::path::Path;
use std::sync::Arc;

use filament_contract_model::CheckedPackageEvidence;
use filament_semantic_value::provenance::OccurrenceKey;
use fsl_analyze::analyze::document::{settle_package_run, PackageRun};
use fsl_analyze::analyze::Engines;
use fsl_package::{
    AdmittedDependencyPackage, BarePackage, BareSupply, DependencyArtifact, ReadEqualityRows,
    ReadIdentityRows, V2ReadLimits,
};
use fsl_semantics::library::bundle::DefinitionCatalog;
use fsl_replay_base::test_support::{fixture_origin, FixtureContext};
use ix_trace_rs::trace;
use serde_json::{json, Value};

use super::{
    compose, composition, dependency_directory, label, library, package_handoff, request_for,
    Workspace,
};
use crate::analyze_cli_support::Fr290;

const OWNER: &str = "test/part-b";
const FORMULA: &str = "always holds(c.value <= 2)";

fn dependency(
    ws: &Workspace,
    name: &str,
    evidence: &CheckedPackageEvidence,
    catalog: &DefinitionCatalog,
) -> DependencyArtifact {
    let path = dependency_directory(ws, name);
    let file = |name| std::fs::read(path.join(name)).expect("dependency file");
    let limits = V2ReadLimits::fixture();
    let fixture = FixtureContext::new();
    let mut budget = limits.native_join_budget(fsl_replay_base::test_support::fixture_bounds())
        .with_execution(fixture.bounds(), fixture.storage());
    let package = AdmittedDependencyPackage::read(
        file("checked-package.json"),
        evidence,
        catalog,
        limits,
        &mut budget,
    )
    .expect("the component admits");
    let identity_bytes = file("identities.json");
    let equality_bytes = file("equality.json");
    let identities = ReadIdentityRows::read(&identity_bytes, package.package(), &mut budget)
        .expect("the component identities");
    let equality = ReadEqualityRows::read(
        &equality_bytes,
        package.package(),
        fixture.bounds(),
        fixture.storage(),
    )
        .expect("the component equalities");
    DependencyArtifact::from_admission(
        package,
        (identity_bytes.into(), identities),
        (equality_bytes.into(), equality),
    )
}

fn clause_occurrence(artifact: &DependencyArtifact) -> OccurrenceKey {
    let package = artifact.package.as_ref();
    let row = package
        .temporal_clause_names()
        .expect("temporal names")
        .iter()
        .find(|row| row.name.as_ref() == "Capped")
        .expect("the selected clause");
    let fixture = FixtureContext::new();
    let node = fsl_package::checked_views::temporal_subject(
        package,
        &row.declaration,
        fixture.bounds(),
        fixture.storage(),
    )
        .expect("the clause form fits the bounds")
        .expect("the clause form")
        .declaration_key(fixture.bounds(), fixture.storage())
        .expect("the declaration key fits the bounds")
        .expect("the declaration key");
    OccurrenceKey::new(node, fixture_origin("claim", row.occurrence))
}

#[trace("FR-1051-AC-43")]
#[test]
fn dependency_replay_binds_bytes_to_the_original_admission() {
    let body = compose("Sys", "interface", "");
    let items = json!([composition("Sys")]);
    let ws = Workspace::new("composition-actual-admission");
    let path = request_for(&ws, &body, FORMULA, Some(items.clone()));
    package_handoff(&ws, &path);
    let other_ws = Workspace::new("composition-other-admission");
    let other = request_for(&other_ws, &body, FORMULA, Some(items));
    other_ws.write(
        "part-b.fsl",
        format!(
            "{}\nfunction Unrelated using v(): Integer pure {{ 2 }}\n",
            library(FORMULA, "Capped"),
        )
        .as_bytes(),
    );
    package_handoff(&other_ws, &other);

    let root = fsl_command::checked_handoff::compile(&ws.path("handoff")).expect("the root admits");
    let evidence = fsl_package::checked_package_evidence(root.packages(), &BTreeMap::new())
        .expect("model evidence");
    let catalog = DefinitionCatalog::default();
    let left = dependency(&ws, "test/part-a", &evidence, &catalog);
    let genuine = dependency(&ws, OWNER, &evidence, &catalog);
    let foreign = dependency(&other_ws, OWNER, &evidence, &catalog);
    assert_eq!(genuine.identity, foreign.identity);
    assert_eq!(clause_occurrence(&genuine), clause_occurrence(&foreign));
    assert_ne!(genuine.bytes, foreign.bytes);
    let mut split = genuine.clone();
    split.bytes = Arc::clone(&foreign.bytes);
    let good = [left.clone(), genuine.clone()];
    let substituted = [left, split];

    let exact = package_item(&ws, &path, &root, &catalog, &good, &good, true);
    assert_eq!(label(&exact), "refuted", "{exact}");
    assert!(exact["counterexample"].is_object(), "{exact}");
    assert_eq!(exact["replay"]["reproduced"], true, "{exact}");
    for (owners, attaches) in [(&good, true), (&substituted, false)] {
        let refused = package_item(&ws, &path, &root, &catalog, owners, &substituted, attaches);
        for member in ["claim_name", "package", "request_index"] {
            assert_eq!(refused[member], exact[member], "{refused}");
        }
        assert_eq!(
            refused["request"]["claim"]["occurrence"], exact["request"]["claim"]["occurrence"],
            "{refused}"
        );
        assert_eq!(
            refused["request"]["temporal"], exact["request"]["temporal"],
            "{refused}"
        );
        assert_eq!(refused["exploration"], exact["exploration"], "{refused}");
        assert_eq!(label(&refused), "inconclusive", "{refused}");
        assert_eq!(
            refused["record"]["cause"],
            json!({"kind":"replay-refused","code":"invalid_runtime_input"}),
        );
        assert!(refused.get("counterexample").is_none(), "{refused}");
        assert!(refused.get("replay").is_none(), "{refused}");
    }
}

fn package_item(
    ws: &Workspace,
    path: &Path,
    root: &fsl_command::checked_handoff::CompiledHandoff,
    catalog: &DefinitionCatalog,
    owners: &[DependencyArtifact],
    transport: &[DependencyArtifact],
    attaches: bool,
) -> Value {
    let read =
        |name| std::fs::read(ws.path(&format!("handoff/{name}.json"))).expect("handoff file");
    let bytes = read("checked-package");
    let identity_bytes = read("identities");
    let equality_bytes = read("equality");
    let limits = V2ReadLimits::fixture();
    let fixture = FixtureContext::new();
    let mut budget = limits.native_join_budget(fsl_replay_base::test_support::fixture_bounds())
        .with_execution(fixture.bounds(), fixture.storage());
    let dependencies = owners
        .iter()
        .map(|owner| (owner.identity.clone(), Arc::clone(&owner.package)))
        .collect();
    let evidence = fsl_package::checked_package_evidence(root.packages(), &dependencies)
        .expect("the root's models and its original component admissions");
    let package = fsl_package::admit_checked_package_with_catalog(
        &bytes,
        &evidence,
        catalog,
        limits,
        &mut budget,
    )
    .expect("the root admits against these component admissions");
    let identities =
        ReadIdentityRows::read(&identity_bytes, &package, &mut budget).expect("root identities");
    let equality = ReadEqualityRows::read(
        &equality_bytes,
        &package,
        fixture.bounds(),
        fixture.storage(),
    ).expect("root equalities");
    let bare = BarePackage::new(&package)
        .with_canonical_bytes(&bytes)
        .with_dependency_artifacts(owners, &mut budget)
        .expect("the dependencies join")
        .with_supply(
            BareSupply {
                identities: &identities,
                equality: Some(&equality),
            },
            &mut budget,
        )
        .expect("the root joins");
    let original = bare.dependency_views()[1].canonical_bytes();
    if attaches {
        assert!(std::ptr::eq(
            original.expect("the admitted component retains its bytes"),
            owners[1].bytes.as_ref()
        ));
    } else {
        assert_eq!(original, None);
    }
    let input = fsl_command::command::prepare_analyze(path, Default::default())
        .expect("the request prepares")
        .into_input();
    let binding = input.subject.binding(root.packages(), &input.documents);
    let result = settle_package_run(
        PackageRun {
            package: &bare,
            package_bytes: &bytes,
            supply: fsl_replay::HandoffSupply {
                dependencies: transport,
                identities: &identity_bytes,
                equality: Some(&equality_bytes),
                definition_catalog: catalog,
            },
            subject: input.subject,
            binding,
            items: input.items.as_deref(),
            engines: &Engines::fsl().expect("an engine registry"),
            limits: input.limits,
            budget,
            certification: Default::default(),
            invocation: input.invocation,
            source_observation: input.source_observation,
        },
        &Fr290,
        fixture.bounds().cancel(),
    )
    .expect("the composition settles");
    result.document["items"]
        .as_array()
        .expect("items")
        .iter()
        .find(|item| item["claim_name"] == "Capped")
        .expect("the selected premise")
        .clone()
}
