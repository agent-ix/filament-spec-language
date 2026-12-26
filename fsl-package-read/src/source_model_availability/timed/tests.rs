// SPDX-License-Identifier: AGPL-3.0-or-later
//! Original source-fault authority at the timed-root boundary.

use super::*;
use crate::bare::{BareSupply, ReadIdentityRows};
use crate::equality_file::ReadEqualityRows;
use crate::BarePackage;
use filament_contract_model::{NativeJoinLocus, NativeJoinLocusSource};
use filament_exact::{Bounds, Cancel, CancelCause, StorageBudget};
use fsl_package_base::V2ReadLimits;
use fsl_semantics::check::StateModelAssembly;
use ix_trace_rs::trace;
use std::collections::BTreeMap;

// These three byte files are emitted together by the source fixture in
// fsl-eval's timed_availability_tests; only optional operation_effects is absent.
fn fixture(duplicate_model: bool, check: impl FnOnce(&BarePackage<'_>)) {
    let (setup_bounds, setup_storage) = V2ReadLimits::fixture().execution_resources(&Cancel::new());
    let packages = fsl_model_intake::package_input(
        [include_bytes!(concat!(
            env!("CARGO_MANIFEST_DIR"),
            "/../examples/config-version/model.semantic-ir.json"
        ))
        .as_slice()],
        &setup_bounds,
        &setup_storage,
    )
    .unwrap();
    let limits = fsl_package_base::V2ReadLimits::bounded(1 << 24);
    let mut wire: serde_json::Value =
        serde_json::from_slice(include_bytes!("fixtures/package.json")).unwrap();
    let original = crate::package_admission::admit_checked_package(
        &serde_json::to_vec(&wire).unwrap(),
        &packages,
        limits,
    )
    .unwrap();
    let (authority_bounds, authority_storage) = limits.execution_resources(&Cancel::new());
    let original_identities = ReadIdentityRows::read(
        include_bytes!("fixtures/identities.json"),
        &original,
        &authority_bounds,
        &authority_storage,
    )
    .unwrap();
    if duplicate_model {
        let roots =
            TimedModelNodes::from_admitted(&original, &authority_bounds, &authority_storage)
                .unwrap();
        let owner = &original_identities.source_objects()[0].structural_node;
        let source = roots.iter().find(|root| &root.model == owner).unwrap();
        let imported = roots.iter().find(|root| &root.model != owner).unwrap();
        assert_ne!(
            source.source.metadata.node_id,
            imported.source.metadata.node_id
        );
        let imported_id = serde_json::to_value(&imported.metadata.node_id).unwrap();
        let node = wire["semantic_graph"]["nodes"]
            .as_array_mut()
            .unwrap()
            .iter_mut()
            .find(|node| node["node_id"] == imported_id)
            .unwrap();
        let model = node["body"]["members"]
            .as_array_mut()
            .unwrap()
            .iter_mut()
            .find(|member| member["name"] == "model")
            .unwrap();
        let original_model = model["value"]["target"].clone();
        let source_model = serde_json::to_value(&source.model).unwrap();
        model["value"]["target"] = source_model.clone();
        let dependency = node["dependencies"]
            .as_array_mut()
            .unwrap()
            .iter_mut()
            .find(|dependency| **dependency == original_model)
            .unwrap();
        *dependency = source_model;
    }
    let admitted = crate::package_admission::admit_checked_package(
        &serde_json::to_vec(&wire).unwrap(),
        &packages,
        limits,
    )
    .expect("the distinct dense roots are strictly admitted before availability filtering");
    let identities = ReadIdentityRows::read(
        include_bytes!("fixtures/identities.json"),
        &admitted,
        &authority_bounds,
        &authority_storage,
    )
    .unwrap();
    let equality = ReadEqualityRows::read(
        include_bytes!("fixtures/equality.json"),
        &admitted,
        &authority_bounds,
        &authority_storage,
    )
    .unwrap();
    let bare = BarePackage::new(&admitted)
        .with_supply(
            BareSupply {
                identities: &identities,
                equality: Some(&equality),
            },
            &authority_bounds,
            &authority_storage,
        )
        .unwrap();
    check(&bare);
}

fn phase_locus() -> NativeJoinLocus {
    NativeJoinLocus {
        source: NativeJoinLocusSource::Package,
        form: "timed-root-boundary",
    }
}

fn prepare_owner<'p>(
    bare: &'p BarePackage<'p>,
    bounds: &Bounds,
    storage: &StorageBudget,
) -> (UnavailableSourceModels<'p>, WireGraph) {
    let (_, mut owner) =
        UnavailableSourceModels::read_bounded(bare, true, true, bounds, storage, None).unwrap();
    let mut preparation = InputPreparation::new(bounds, storage, phase_locus());
    owner.prepare_timed_models(&mut preparation).unwrap();
    let graph = bare.package().resolved_graph();
    let keys = WireGraph::try_with_operand_rows_native(
        graph.nodes.iter().map(|node| &node.node_id),
        &graph.operand_rows,
        &mut preparation,
    )
    .unwrap();
    (owner, keys)
}

#[test]
#[trace("FR-940-AC-67", "FR-940-AC-76", "FR-940-AC-77")]
fn unavailable_duplicate_model_roots_refuse_the_second_original_root() {
    fixture(true, |bare| {
        let (bounds, storage) = V2ReadLimits::fixture().execution_resources(&Cancel::new());
        let (owner, keys) = prepare_owner(bare, &bounds, &storage);
        let [first, second] = owner.timed_model_nodes() else {
            panic!("two genuine roots")
        };
        assert_eq!(first.model, second.model);
        assert_ne!(first.metadata.node_id, second.metadata.node_id);
        assert_ne!(
            first.source.metadata.node_id,
            second.source.metadata.node_id
        );
        let state = StateModel::from_views(
            Vec::new(),
            filament_semantic_value::declaration::TypeEnvironment::default(),
            Default::default(),
        );
        let operations = state
            .operation_table(&BTreeMap::new(), &bounds, &storage)
            .unwrap();
        let mut preparation = InputPreparation::new(&bounds, &storage, phase_locus());
        let Err(BareTimedModelFailure::Unread(node)) =
            owner.direct_dense_tables(&state, &operations, &keys, &mut preparation)
        else {
            panic!("a second root cannot claim the same unavailable source owner")
        };
        assert_eq!(node, second.metadata.node_id);
    });
}

fn source_root<'a>(owner: &'a UnavailableSourceModels<'_>) -> &'a TimedModelNodes {
    let declaring = &owner.package.supply().unwrap().identities.source_objects()[0].structural_node;
    owner
        .timed_model_nodes()
        .iter()
        .find(|root| &root.model == declaring)
        .unwrap()
}

/// The original native stop, whether the join reported it as source input or as the outer stop.
fn native_stop(error: BareTimedModelFailure) -> crate::input_preparation::InputPreparationStop {
    match error {
        BareTimedModelFailure::SourceInput(original) => {
            let SourceModelInputReadError::Preparation(original) = *original else {
                panic!("native preparation is not a semantic source-model fault")
            };
            original.stop().unwrap().clone()
        }
        BareTimedModelFailure::Stopped(original) => original,
        other => panic!("the original native stop must survive: {other:?}"),
    }
}

#[test]
#[trace("FR-940-AC-67", "FR-940-AC-77")]
fn unavailable_root_cancellation_stops_the_join_and_consumption() {
    fixture(false, |bare| {
        let (bounds, storage) = V2ReadLimits::fixture().execution_resources(&Cancel::new());
        let (owner, keys) = prepare_owner(bare, &bounds, &storage);
        bounds.cancel().cancel(CancelCause::Deadline);
        let mut consumed = BTreeSet::new();
        let failure = owner
            .consume_if_unavailable(
                source_root(&owner),
                &keys,
                &mut consumed,
                &mut InputPreparation::new(&bounds, &storage, phase_locus()),
                false,
            )
            .unwrap_err();
        assert_eq!(
            native_stop(failure),
            filament_exact::Stop::Cancelled {
                cause: CancelCause::Deadline
            }
        );
        assert!(
            consumed.is_empty(),
            "a stopped consumption is not published"
        );
    });
}

#[test]
#[trace("FR-940-AC-67", "FR-940-AC-77")]
fn duplicate_model_comparison_stops_on_the_original_cancellation() {
    fixture(false, |bare| {
        let (bounds, storage) = V2ReadLimits::fixture().execution_resources(&Cancel::new());
        let (owner, _) = prepare_owner(bare, &bounds, &storage);
        let roots = owner.timed_model_nodes();
        bounds.cancel().cancel(CancelCause::Deadline);
        let failure = crate::bare_timed::check_timed_model_owner(
            &roots[1],
            &roots[..1],
            &mut InputPreparation::new(&bounds, &storage, phase_locus()),
        )
        .unwrap_err();
        assert_eq!(
            native_stop(failure),
            filament_exact::Stop::Cancelled {
                cause: CancelCause::Deadline
            }
        );
    });
}
