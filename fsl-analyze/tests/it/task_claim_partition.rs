// SPDX-License-Identifier: AGPL-3.0-or-later
//! Authenticated claims retain separate task premises despite equal display labels.

use filament_checked::model::task::Wcet;
use filament_exact::Rational;
use fsl_eval::simulation::model::{ModelSystem, PackageModelInput, TaskProductPlan, TimedSystem};
use fsl_package::{BarePackage, BareSupply, EmitLimits, V2ReadLimits};
use fsl_replay_base::test_support::prelude::*;
use fsl_semantics::model::accounting::ModelNormalizationLimits;
use ix_trace_rs::trace;
use serde_json::{json, Value};

fn assert_integer(actual: &Rational, expected: u64) {
    assert_eq!(actual, &fixture_rational(i128::from(expected), 1));
}

#[trace("FR-940-AC-76")]
#[test]
fn equal_task_set_labels_keep_each_admitted_claims_own_tasks_and_releases() {
    let declarations = "taskset Tasks { task command periodic 4 ms deadline 2 ms bcet 1 ms wcet 1 ms priority 1 lo; }\n\
        release Tasks.command on M::Call::send;\n\
        mode Tasks hi on M::Call::reply;\n\
        schedulable TaskClaim on Tasks under fixed_priority;\n\
        taskset Other { task command periodic 4 ms deadline 1 ms bcet 3 ms wcet 3 ms priority 1 lo; }\n\
        release Other.command on M::Call::send;\n\
        mode Other hi on M::Call::timeout;\n\
        schedulable OtherClaim on Other under fixed_priority;\n";
    let body = crate::analyze_family_support::rpc_body_with(3, ">= 1", ">=", declarations);
    let world = crate::timed_world::world(
        &crate::zone_search::rpc_document(),
        crate::zone_search::TIMED,
        &body,
    );
    let source = world.request();
    let emission = fsl_package::original_source_operation(&world.package)
        .and_then(|mut operation| {
            operation.emit(&fsl_package::EmitRequest::new(EmitLimits::fixture()))
        })
        .expect("emit both genuine source task claims");
    let original: Value =
        serde_json::from_slice(emission.package().bytes()).expect("emitted task package JSON");
    let mut relabeled = original.clone();
    let rows = relabeled["schedulability_claims"]
        .as_array_mut()
        .expect("authenticated task claim rows");
    assert_eq!(rows.len(), 2, "both authored task claims are present");
    assert_eq!(
        rows.iter().filter(|row| row["task_set"] == "Other").count(),
        1
    );
    for row in rows {
        row["task_set"] = json!("Tasks");
    }
    let bytes = serde_json::to_vec(&relabeled).expect("relabeled package bytes");
    let admitted =
        fsl_package::admit_checked_package(&bytes, source.packages, V2ReadLimits::fixture())
            .expect("strict admission permits equal task-set display labels");
    let witness_bounds = fsl_replay_base::test_support::fixture_bounds();
    let (_, witness_storage) = V2ReadLimits::fixture().execution_resources(witness_bounds.cancel());
    let identities =
        fsl_package::identity_rows(&emission, &admitted, witness_bounds, &witness_storage)
            .expect("the original genuine identity witnesses still join");
    let equality =
        fsl_package::equality_witness(&emission, &admitted, witness_bounds, &witness_storage)
            .expect("the original genuine equality witnesses still join");
    let bare = BarePackage::new(&admitted)
        .with_supply(
            BareSupply {
                identities: &identities,
                equality: Some(&equality),
            },
            witness_bounds,
            &witness_storage,
        )
        .expect("authentic source-free task supply");
    let owner = PackageModelInput::of_bounded(
        &bare,
        source.packages,
        ModelNormalizationLimits::default(),
        witness_bounds,
        &witness_storage,
    )
    .expect("each admitted claim prepares its own native task premises");
    let input = owner.input();
    let timed_model = input
        .timed_models
        .first()
        .expect("the admitted RPC timed model");
    let mut request = source.clone();
    request.input = input.clone();
    let root = crate::route::TestRoot::new();
    let mut exec = root.exec();
    let system = ModelSystem::new(request, &mut exec)
        .expect("package model uses the original selected owners");
    let timed = TimedSystem::in_package(
        &system,
        timed_model.model(),
        timed_model.model_node().package(),
        &exec,
    )
    .expect("the admitted RPC timed subject");
    let selected_model = source
        .input
        .model_identity("M")
        .expect("original RPC identity");
    for (name, work, deadline, switch) in [
        ("TaskClaim", 1, 2, "reply"),
        ("OtherClaim", 3, 1, "timeout"),
    ] {
        let plan =
            TaskProductPlan::new(&timed, name, &exec).expect("claim-specific public task plan");
        let row = admitted
            .claim_names()
            .unwrap()
            .iter()
            .find(|row| row.name.as_ref() == name)
            .expect("authenticated claim occurrence");
        let declaration = bare
            .node_key(&row.declaration, witness_bounds, &witness_storage)
            .expect("claim declaration identity fits")
            .expect("claim declaration identity");
        assert_eq!(plan.claim.node(), Some(&declaration));
        assert_eq!(plan.claim.occurrence(), row.occurrence.ordinal);
        assert_eq!(plan.claim.name(), name);
        assert_eq!(plan.task_set.name(), "Tasks");
        let [task] = plan.task_set.tasks() else {
            panic!("each selected claim retains exactly its own task");
        };
        assert_eq!(task.name(), "command");
        assert_integer(task.deadline(), deadline);
        assert_integer(task.bcet(), work);
        let Wcet::Single(wcet) = task.wcet() else {
            panic!("the genuine task has a single execution budget");
        };
        assert_integer(wcet, work);
        let [release] = plan.releases.as_slice() else {
            panic!("selecting one claim must not duplicate its sibling's release");
        };
        assert_eq!(release.release.task_set(), "Tasks");
        assert_eq!(release.release.operation().name(), "send");
        let [mode] = plan.mode_switches.as_slice() else {
            panic!("one mode switch belonging to this claim");
        };
        assert_eq!(mode.declaration.task_set(), "Tasks");
        assert_eq!(mode.declaration.operation().name(), switch);
        for operation in [release.release.operation(), mode.declaration.operation()] {
            assert_eq!(operation.model(), selected_model);
            assert_eq!(operation.key().package, selected_model);
        }
        assert_eq!(
            release.task, task,
            "the release selects this claim's exact task premises"
        );
        assert_eq!(plan.tasks.len(), 1);
        assert_eq!(plan.tasks[0].releases, [0]);
    }
}
