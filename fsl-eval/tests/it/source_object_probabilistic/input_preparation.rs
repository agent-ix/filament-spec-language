// SPDX-License-Identifier: AGPL-3.0-or-later
//! Successful source-unit construction holds its bytes on the caller's
//! original native context and observes that context's cancellation.

use super::*;
use filament_contract_model::{NativeJoinBudget, NativeJoinLocus, NativeJoinLocusSource};
use filament_exact::{Bounds, Cancel, CancelCause, Stop, StorageBudget, StorageClass};
use fsl_package_base::wire_id::NativeWireGraphError;
use fsl_package_read::input_preparation::{InputPreparationFailure, InputPreparationStop};
use fsl_package_read::source_model_read::{SourceModelInput, SourceModelInputReadError};
use fsl_semantics::model::domain_package::DomainPackageRecord;

const FIELDS: usize = 48;

fn large_unit() -> CheckedPackage {
    let mut body = String::from("object O {\n");
    for field in 0..FIELDS {
        body.push_str(&format!("f{field}: Int[0, 9];\n"));
    }
    body.push_str(
        "operation step(k: Int[0, 9]) modifies self.f0;\n}\n\
         random O::step(k) ~ { 0: 1, 9: 1 };\n\
         workload W on O { weight O::step = 1; }\n",
    );
    checked(&body)
}

/// The fixture's native context over the caller's `bounds` and a live owner
/// of `bytes`.
fn native_context(bounds: &Bounds, owner: &StorageBudget) -> NativeJoinBudget {
    let limits = V2ReadLimits::fixture();
    NativeJoinBudget::new(limits.work, owner.bound()).with_execution(bounds, owner)
}

fn fixture_bounds() -> Bounds {
    V2ReadLimits::fixture()
        .native_join_budget(fsl_replay_base::test_support::fixture_bounds())
        .bounds()
        .clone()
}

fn workspace(bytes: u64) -> StorageBudget {
    StorageBudget::new(StorageClass::Workspace, bytes)
}

fn assert_constructed(inputs: &[SourceModelInput]) {
    let [unit] = inputs else {
        panic!("one original source unit");
    };
    assert_eq!(unit.declarations.len(), 1);
    let model: &fsl_package::SourceModel = unit
        .input
        .as_ref()
        .expect("the complete source model is available");
    assert!(model.unread.is_empty());
    let [package] = model.packages.as_slice() else {
        panic!("one reconstructed model for the original unit");
    };
    let fields: Vec<_> = package
        .records
        .iter()
        .filter_map(|record| match record {
            DomainPackageRecord::FieldMember(field) => Some(field),
            _ => None,
        })
        .collect();
    assert_eq!(fields.len(), FIELDS);
    for (position, field) in fields.iter().enumerate() {
        assert!(field.key.node.ends_with(&format!("/O/f{position}")));
    }
}

fn original_stop(error: SourceModelInputReadError) -> InputPreparationStop {
    match error {
        SourceModelInputReadError::Preparation(InputPreparationFailure::Stop(stop))
        | SourceModelInputReadError::Preparation(InputPreparationFailure::Graph(
            NativeWireGraphError::Funding(stop),
        )) => stop,
        other => panic!("retain the original typed native stop: {other:?}"),
    }
}

/// Construct the unit on a context whose owner holds `bytes`, and report
/// whether it completed; the owner holds no bytes once everything is dropped.
fn constructs_within(bare: &BarePackage<'_>, bytes: u64) -> Result<(), Stop> {
    let owner = workspace(bytes);
    let mut original = native_context(&fixture_bounds(), &owner);
    let result = bare
        .source_model_inputs_with_native_budget(&mut original, None)
        .map(|model| assert_constructed(&model))
        .map_err(original_stop);
    drop(original);
    assert_eq!(owner.live(), 0, "every byte returns to the caller's owner");
    result
}

#[trace("FR-940-AC-67", "FR-940-AC-77")]
#[test]
fn successful_large_source_unit_holds_its_bytes_on_the_callers_owner() {
    let package = large_unit();
    through_the_route(
        "source-object-probabilistic",
        &package,
        |bare: &BarePackage<'_>| {
            let owner = workspace(route::STORAGE_BYTES);
            let mut retained = native_context(&fixture_bounds(), &owner);
            let keys = {
                let mut preparation = fsl_package::input_preparation::InputPreparation::of(
                    &retained,
                    NativeJoinLocus {
                        source: NativeJoinLocusSource::Package,
                        form: "source-model-input",
                    },
                );
                let graph = bare.package().resolved_graph();
                fsl_package_base::wire_id::WireGraph::try_with_operand_rows_native(
                    graph.nodes.iter().map(|node| &node.node_id),
                    &graph.operand_rows,
                    &mut preparation,
                )
                .expect("the original caller holds its retained canonical graph")
            };
            let model = bare
                .source_model_inputs_with_native_budget(&mut retained, Some(&keys))
                .expect("source construction borrows the retained graph");
            assert_constructed(&model);

            let mut least = 0_u64;
            let mut most = route::STORAGE_BYTES;
            constructs_within(bare, most).expect("the generous owner completes the unit");
            while least < most {
                let middle = least + (most - least) / 2;
                if constructs_within(bare, middle).is_ok() {
                    most = middle;
                } else {
                    least = middle + 1;
                }
            }
            assert!(
                least > 0,
                "the construction holds bytes on the caller's owner"
            );
            constructs_within(bare, least).expect("the held bytes admit the construction");
            let stop = constructs_within(bare, least - 1)
                .expect_err("one byte below the held bytes stops the construction");
            assert!(
                matches!(stop, Stop::Physical(_)),
                "a short owner is a storage stop: {stop:?}"
            );
        },
    );
}

#[trace("FR-940-AC-67", "FR-940-AC-77")]
#[test]
fn successful_large_source_unit_observes_the_callers_cancellation() {
    let package = large_unit();
    through_the_route(
        "source-object-probabilistic",
        &package,
        |bare: &BarePackage<'_>| {
            let cancel = Cancel::new();
            let bounds = Bounds::new(*fixture_bounds().limits(), cancel.clone());
            let owner = workspace(route::STORAGE_BYTES);
            let mut original = native_context(&bounds, &owner);
            let model = bare
                .source_model_inputs_with_native_budget(&mut original, None)
                .expect("the live handle lets the construction complete");
            assert_constructed(&model);
            drop(model);
            cancel.cancel(CancelCause::Deadline);
            let stop = original_stop(
                bare.source_model_inputs_with_native_budget(&mut original, None)
                    .expect_err("the cancelled caller stops construction"),
            );
            assert_eq!(
                stop,
                Stop::Cancelled {
                    cause: CancelCause::Deadline
                }
            );
        },
    );
}
