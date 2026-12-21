// SPDX-License-Identifier: AGPL-3.0-or-later
//! Source/package task input parity through the ordinary request front end.

use ix_trace_rs::trace;
use serde_json::{json, Value};

use crate::analyze_cli_support::{analyze, label, package_selection, request_over, Workspace};

#[path = "task_product_input_fixture.rs"]
mod fixture;

#[path = "task_claim_partition.rs"]
mod task_claim_partition;

#[path = "task_input_preparation.rs"]
mod task_input_preparation;

#[path = "task_input_selection.rs"]
mod task_input_selection;

fn paired(name: &str, work: u32, deadline: u32, items: Value) -> (Value, i32) {
    paired_with_snapshots(
        name,
        work,
        deadline,
        items,
        &[crate::analyze_family_support::rpc_snapshot()],
    )
}

fn paired_with_snapshots(
    name: &str,
    work: u32,
    deadline: u32,
    items: Value,
    snapshots: &[Vec<u8>],
) -> (Value, i32) {
    let workspace = Workspace::new(name);
    let path = request_over(
        &workspace,
        &fixture::unit(work, deadline),
        &crate::zone_search::rpc_document(),
        snapshots,
        json!({"items": items}),
    );
    let source = analyze(&path);
    let request: Value =
        serde_json::from_slice(&std::fs::read(&path).expect("request")).expect("request JSON");
    let (selected, _) = package_selection(&workspace, &request["request"]);
    std::fs::remove_file(workspace.path("program.fsl")).expect("remove source");
    std::fs::remove_dir_all(workspace.path("handoff/sources")).expect("remove handoff sources");
    let package = analyze(
        &workspace.write(
            "task-package.json",
            json!({"format": "native-analyze/1", "request": selected})
                .to_string()
                .as_bytes(),
        ),
    );
    assert_eq!(
        package.document(),
        source.document(),
        "equal task item documents"
    );
    assert_eq!(package.exit, source.exit, "equal task process exits");
    (package.document(), package.exit)
}

#[trace("FR-940-AC-76")]
#[test]
fn admitted_task_product_proves_after_source_removal() {
    let (document, exit) = paired(
        "task-input-proved",
        1,
        2,
        json!([{"claim": "TaskClaim", "backend": "en-6"}]),
    );
    assert_eq!(exit, 0, "{document}");
    let item = &document["items"][0];
    assert_eq!(label(item), "proved", "{item}");
    assert_eq!(item["record"]["basis"]["type"], "zone-certified", "{item}");
    assert_eq!(item["record"]["certification"], "certified", "{item}");
}

#[trace("FR-940-AC-76")]
#[test]
fn admitted_task_product_replays_a_missed_deadline_after_source_removal() {
    let (document, exit) = paired(
        "task-input-missed",
        3,
        1,
        json!([{"claim": "TaskClaim", "backend": "en-6"}]),
    );
    assert_eq!(exit, 10, "{document}");
    let item = &document["items"][0];
    assert_eq!(label(item), "refuted", "{item}");
    assert_eq!(item["replay"]["reproduced"], true, "{item}");
}

#[trace("FR-940-AC-76")]
#[test]
fn admitted_task_product_preserves_independent_required_and_optional_siblings() {
    let (document, exit) = paired(
        "task-input-siblings",
        3,
        1,
        json!([
            {"claim": "IndependentClaim", "required": true},
            {"claim": "TaskClaim", "backend": "en-6", "required": true},
            {"claim": "IndependentClaim", "required": false}
        ]),
    );
    assert_eq!(exit, 10, "{document}");
    let items = document["items"].as_array().expect("ordered sibling items");
    assert_eq!(
        items.iter().map(label).collect::<Vec<_>>(),
        ["proved", "refuted", "proved"]
    );
}

#[trace("FR-940-AC-76")]
#[test]
fn admitted_task_product_retains_original_exhausted_task_work_bound() {
    let (document, exit) = paired(
        "task-input-task-work",
        3,
        1,
        json!([{"claim": "TaskClaim", "backend": "en-6", "temporal": {"limits": {"max_task_product_work": 1}}}]),
    );
    assert_eq!(exit, 22, "{document}");
    let item = &document["items"][0];
    assert_eq!(label(item), "incomplete", "{item}");
    let cause = &item["record"]["cause"];
    assert_eq!(cause["kind"], "limit-reached", "{item}");
    assert_eq!(cause["limit"], "max_task_product_work", "{item}");
    assert_eq!(cause["value"], 1, "{item}");
    assert_eq!(
        cause["setting"], "temporal.limits.max_task_product_work",
        "{item}"
    );
    assert_eq!(
        item["accounting"]["limits"]["max_task_product_work"], 1,
        "{item}"
    );
    assert!(
        item["accounting"]["reached"]
            .as_array()
            .expect("original reached limits")
            .iter()
            .any(|limit| limit == "max_task_product_work"),
        "{item}"
    );
}

#[trace("FR-940-AC-76")]
#[test]
fn admitted_task_product_retains_original_exhausted_check_work_bound() {
    let (document, exit) = paired(
        "task-input-check-work",
        1,
        2,
        json!([{"claim": "TaskClaim", "backend": "en-6", "temporal": {"limits": {"max_check_work": 1}}}]),
    );
    assert_eq!(exit, 22, "{document}");
    let item = &document["items"][0];
    assert_eq!(label(item), "incomplete", "{item}");
    let cause = &item["record"]["cause"];
    assert_eq!(cause["kind"], "limit-reached", "{item}");
    assert_eq!(cause["limit"], "max_check_work", "{item}");
    assert_eq!(cause["value"], 1, "{item}");
    assert_eq!(cause["setting"], "zone_check.max_check_work", "{item}");
    assert_eq!(item["accounting"]["limits"]["max_check_work"], 1, "{item}");
    assert!(
        item["accounting"]["reached"]
            .as_array()
            .expect("original reached limits")
            .iter()
            .any(|limit| limit == "max_check_work"),
        "{item}"
    );
}

#[trace("FR-940-AC-76")]
#[test]
fn admitted_task_input_preserves_original_cancellation_and_live_storage() {
    use filament_exact::{Cancel, CancelCause, PhysicalStop, Stop};
    use fsl_eval::simulation::model::PackageModelInput;
    use fsl_package::{BarePackage, BareSupply, EmitLimits, V2ReadLimits};
    use fsl_replay_base::test_support::FixtureContext;
    use fsl_semantics::model::accounting::ModelNormalizationLimits;

    let world = crate::timed_world::world(
        &crate::zone_search::rpc_document(),
        crate::zone_search::TIMED,
        &fixture::body(1, 2),
    );
    let source = world.request();
    let emission = fsl_package::original_source_operation(&world.package)
        .and_then(|mut operation| {
            operation.emit(&fsl_package::EmitRequest::new(EmitLimits::fixture()))
        })
        .expect("emit authentic task package");
    let admitted = fsl_package::admit_checked_package(
        emission.package().bytes(),
        source.packages,
        V2ReadLimits::fixture(),
    )
    .expect("admit emitted task package");
    let original_bounds = fsl_replay_base::test_support::fixture_bounds();
    let (_, original_storage) = V2ReadLimits::fixture().execution_resources(original_bounds.cancel());
    let identities = fsl_package::identity_rows(&emission, &admitted, original_bounds, &original_storage)
        .expect("admitted identity rows");
    let equality = fsl_package::equality_witness(&emission, &admitted, original_bounds, &original_storage)
        .expect("admitted equality rows");
    let bare = BarePackage::new(&admitted)
        .with_supply(
            BareSupply {
                identities: &identities,
                equality: Some(&equality),
            },
            original_bounds,
            &original_storage,
        )
        .expect("authentic task identity supply");
    let owner = PackageModelInput::of_bounded(
        &bare,
        source.packages,
        ModelNormalizationLimits::default(),
        original_bounds,
        &original_storage,
    )
    .expect("task model input");
    let input = owner.input();
    let selected = bare
        .package()
        .schedulability_claims()
        .map(|claim| (claim.declaration().clone(), claim.occurrence().ordinal))
        .collect::<std::collections::BTreeSet<_>>();
    let storage = &original_storage;
    for cause in [CancelCause::Requested, CancelCause::Deadline] {
        let fixture = match cause {
            CancelCause::Requested => {
                let cancel = Cancel::new();
                cancel.cancel(cause);
                FixtureContext::new().with_cancel(cancel)
            }
            CancelCause::Deadline => FixtureContext::new().with_deadline(),
        };
        let stopped = V2ReadLimits::fixture()
            .native_join_budget(fixture.bounds())
            .with_execution(fixture.bounds(), storage);
        let before = storage.live();
        let refusal = bare.task_product_input_for_claims(
            owner.refinement_model(),
            input.operations,
            &selected,
            stopped.bounds(),
            stopped.storage(),
        );
        assert!(
            matches!(refusal, Err(fsl_package::TaskInputRefusal::Preparation(Stop::Cancelled { cause: actual })) if actual == cause)
        );
        assert_eq!(
            storage.live(),
            before,
            "cancelled input retains no new live storage"
        );
    }
    let tasks = bare
        .task_product_input_for_claims(
            owner.refinement_model(),
            input.operations,
            &selected,
            original.bounds(),
            original.storage(),
        )
        .expect("same retained task input under the original allowance");
    for collection in &tasks {
        for claim in collection.claims() {
            let occurrence =
                fsl_semantics::source::schedule_claim_occurrence(claim, original.bounds(), storage)
                    .expect("retained occurrence within original bounds")
                    .expect("retained claim occurrence");
            assert_eq!(Some(collection), input.task_sets_for(&occurrence));
        }
    }
    let bound = storage.bound();
    let held = storage
        .reserve(bound - storage.live())
        .expect("hold remaining live storage");
    let refusal = bare.task_product_input_for_claims(
        owner.refinement_model(),
        input.operations,
        &selected,
        original.bounds(),
        original.storage(),
    );
    assert!(
        matches!(refusal, Err(fsl_package::TaskInputRefusal::Preparation(
        Stop::Physical(PhysicalStop::WorkspaceLimit { bound: actual, .. }),
    )) if actual == bound)
    );
    assert_eq!(storage.live(), bound);
    drop(held);
    let retried = bare
        .task_product_input_for_claims(
            owner.refinement_model(),
            input.operations,
            &selected,
            original.bounds(),
            original.storage(),
        )
        .expect("released storage admits the same original tasks");
    assert_eq!(retried, tasks);
}

#[trace("FR-940-AC-76")]
#[test]
fn missing_task_selection_preserves_independent_required_and_optional_siblings() {
    let (document, exit) = paired(
        "task-input-missing-selection",
        1,
        2,
        json!([
            {"claim": "IndependentClaim", "required": true},
            {"claim": "AbsentTaskClaim", "backend": "en-6", "required": true},
            {"claim": "IndependentClaim", "required": false}
        ]),
    );
    assert_eq!(exit, 20, "{document}");
    let items = document["items"]
        .as_array()
        .expect("ordered item settlements");
    assert_eq!(label(&items[0]), "proved", "{document}");
    assert_eq!(items[1]["category"], "refusal", "{document}");
    assert_eq!(
        items[1]["record"]["diagnostic"]["code"], "invalid_capability",
        "{document}"
    );
    assert_eq!(
        items[1]["record"]["diagnostic"]["cause"], "unknown-claim",
        "{document}"
    );
    assert_eq!(label(&items[2]), "proved", "{document}");
}

#[trace("FR-940-AC-76", "FR-281-AC-12")]
#[test]
fn missing_initial_task_population_stops_shared_binding_before_items() {
    let mut snapshot: Value =
        serde_json::from_slice(&crate::analyze_family_support::rpc_snapshot())
            .expect("RPC snapshot");
    let mut universe = snapshot.clone();
    universe["identity"]["identity"] = json!("u0");
    snapshot["populations"] = json!([]);
    let workspace = Workspace::new("task-input-missing-population");
    let path = request_over(
        &workspace,
        &fixture::unit(1, 2),
        &crate::zone_search::rpc_document(),
        &[
            serde_json::to_vec(&snapshot).expect("missing population initial snapshot"),
            serde_json::to_vec(&universe).expect("complete finite RPC universe"),
        ],
        json!({"items": [
            {"claim": "IndependentClaim", "required": true},
            {"claim": "TaskClaim", "backend": "en-6", "required": true},
            {"claim": "IndependentClaim", "required": false}
        ], "subject": {
            "initial_states": [{"authority": "test", "identity": "s0"}],
            "universes": [{"authority": "test", "identity": "u0"}],
            "proof_bounds": []
        }}),
    );
    let source = analyze(&path);
    let request: Value = serde_json::from_slice(&std::fs::read(&path).expect("source request"))
        .expect("source request JSON");
    let (selected, _) = package_selection(&workspace, &request["request"]);
    std::fs::remove_file(workspace.path("program.fsl")).expect("remove source");
    std::fs::remove_dir_all(workspace.path("handoff/sources")).expect("remove handoff sources");
    let package = analyze(
        &workspace.write(
            "task-missing-population-package.json",
            json!({"format": "native-analyze/1", "request": selected})
                .to_string()
                .as_bytes(),
        ),
    );
    let document = package.document();
    assert_eq!(
        document,
        source.document(),
        "equal missing-population item documents"
    );
    assert_eq!(package.exit, source.exit, "equal missing-population exits");
    assert_eq!(package.exit, 22, "{document}");
    assert_eq!(document["category"], "incomplete", "{document}");
    assert_eq!(
        document["items"],
        json!([]),
        "shared binding fails before any required or optional sibling runs: {document}"
    );
    let diagnostics = document["diagnostics"]
        .as_array()
        .expect("shared binding diagnostics");
    assert_eq!(diagnostics.len(), 1, "{document}");
    assert_eq!(
        diagnostics[0]["code"], "incomplete_population",
        "the original population diagnostic is retained: {document}"
    );
    assert_eq!(
        diagnostics[0]["cause"], "incomplete-scope",
        "the absent initial population keeps its original cause: {document}"
    );
}
