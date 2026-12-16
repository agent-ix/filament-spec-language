// SPDX-License-Identifier: AGPL-3.0-or-later
//! Original source-fault authority at the timed-root boundary.

use super::*;
use crate::bare::{BareSupply, ReadIdentityRows};
use crate::equality_file::ReadEqualityRows;
use crate::BarePackage;
use filament_contract_model::{NativeJoinBudget, NativeJoinLocus, NativeJoinLocusSource};
use filament_exact::Cancel;
use fsl_semantics::check::StateModelAssembly;
use ix_trace_rs::trace;
use std::collections::BTreeMap;

// These three byte files are emitted together by the source fixture in
// fsl-eval's timed_availability_tests; only optional operation_effects is absent.
fn fixture(duplicate_model: bool, check: impl FnOnce(&BarePackage<'_>)) {
    let packages = fsl_model_intake::package_input([include_bytes!(concat!(
        env!("CARGO_MANIFEST_DIR"),
        "/../examples/config-version/model.semantic-ir.json"
    ))
    .as_slice()])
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
    let mut authority = limits.native_join_budget();
    let original_identities = ReadIdentityRows::read(
        include_bytes!("fixtures/identities.json"),
        &original,
        &mut authority,
    )
    .unwrap();
    if duplicate_model {
        let roots = TimedModelNodes::from_admitted(&original).unwrap();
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
        &mut authority,
    )
    .unwrap();
    let equality =
        ReadEqualityRows::read(include_bytes!("fixtures/equality.json"), &admitted).unwrap();
    let bare = BarePackage::new(&admitted)
        .with_supply(
            BareSupply {
                identities: &identities,
                equality: Some(&equality),
            },
            &mut authority,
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
    original: &mut NativeJoinBudget,
    cancel: &Cancel,
) -> (UnavailableSourceModels<'p>, WireGraph) {
    {
        let mut preparation = InputPreparation::new(Some(original), cancel, phase_locus());
        preparation.work(7).unwrap();
        preparation.storage(3, 0).unwrap();
    }
    let (_, mut owner) =
        UnavailableSourceModels::read(bare, true, true, Some(original), cancel, None).unwrap();
    let mut preparation = InputPreparation::new(Some(original), cancel, phase_locus());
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
        let cancel = Cancel::new();
        let mut original = NativeJoinBudget::new(u64::MAX, u64::MAX);
        let (owner, keys) = prepare_owner(bare, &mut original, &cancel);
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
            &filament_semantic_value::declaration::TypeEnvironment::default(),
            Default::default(),
        );
        let operations = state.operation_table(&BTreeMap::new()).unwrap();
        let mut preparation = InputPreparation::new(Some(&mut original), &cancel, phase_locus());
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

fn prefixes(
    bare: &BarePackage<'_>,
) -> (
    filament_contract_model::NativeJoinCharge,
    filament_contract_model::NativeJoinCharge,
    u32,
    u32,
) {
    let cancel = Cancel::new();
    let counting = cancel.count_charges();
    let mut original = NativeJoinBudget::new(u64::MAX, u64::MAX);
    let (owner, keys) = prepare_owner(bare, &mut original, &cancel);
    let setup = original.consumed();
    let setup_polls = cancel.charges();
    assert!(owner
        .timed_root_unavailable(
            source_root(&owner),
            &keys,
            &mut InputPreparation::new(Some(&mut original), &cancel, phase_locus())
        )
        .unwrap());
    let joined = original.consumed();
    let joined_polls = cancel.charges();
    assert!(joined.work > setup.work);
    assert!(joined_polls > setup_polls + 2);
    drop(counting);
    (setup, joined, setup_polls, joined_polls)
}

fn native_stop(
    error: BareTimedModelFailure,
    source_input: bool,
) -> crate::input_preparation::InputPreparationStop {
    match error {
        BareTimedModelFailure::SourceInput(original) => {
            assert!(
                source_input,
                "the failure must retain the expected SourceInput boundary"
            );
            let SourceModelInputReadError::Preparation(original) = *original else {
                panic!("native preparation is not a semantic source-model fault")
            };
            original.stop().unwrap()
        }
        BareTimedModelFailure::Stopped(original) => {
            assert!(
                !source_input,
                "the failure must retain the expected outer Stopped boundary"
            );
            original
        }
        other => panic!("the original native stop must survive: {other:?}"),
    }
}

#[test]
#[trace("FR-940-AC-67", "FR-940-AC-77")]
fn unavailable_root_join_and_consumption_deny_on_the_original_paid_prefix() {
    use crate::input_preparation::InputPreparationStop;
    use filament_contract_model::{
        CheckedTraversalBudgetError, NativeJoinCharge, NativeJoinChargeKind,
    };
    fixture(false, |bare| {
        let (setup, joined, _, _) = prefixes(bare);
        let package_length = {
            let cancel = Cancel::new();
            let mut original = NativeJoinBudget::new(u64::MAX, u64::MAX);
            let (owner, _) = prepare_owner(bare, &mut original, &cancel);
            source_root(&owner).metadata.node_id.package.len() as u64
        };
        let cases = [
            (
                setup.work + 1,
                u64::MAX,
                true,
                NativeJoinChargeKind::Work,
                NativeJoinCharge {
                    work: setup.work + 1,
                    storage: setup.storage,
                },
                phase_locus(),
                1,
            ),
            (
                joined.work,
                u64::MAX,
                false,
                NativeJoinChargeKind::Work,
                joined,
                phase_locus(),
                1,
            ),
            (
                u64::MAX,
                joined.storage,
                true,
                NativeJoinChargeKind::Storage,
                NativeJoinCharge {
                    work: joined.work + 1 + package_length + 1,
                    storage: joined.storage,
                },
                super::super::locus(0),
                u128::from(package_length) + 1,
            ),
        ];
        for (work, storage, source_input, kind, expected_paid, expected_locus, amount) in cases {
            let cancel = Cancel::new();
            let mut original = NativeJoinBudget::new(work, storage);
            let (owner, keys) = prepare_owner(bare, &mut original, &cancel);
            assert_eq!(original.consumed(), setup);
            let mut consumed = BTreeSet::new();
            let failure = owner
                .consume_if_unavailable(
                    source_root(&owner),
                    &keys,
                    &mut consumed,
                    &mut InputPreparation::new(Some(&mut original), &cancel, phase_locus()),
                    false,
                )
                .unwrap_err();
            let InputPreparationStop::Native(CheckedTraversalBudgetError::Exhausted {
                denied,
                bound,
                paid,
                locus,
            }) = native_stop(failure, source_input)
            else {
                panic!("original exhaustion")
            };
            assert_eq!(denied.kind, kind);
            assert_eq!(denied.amount, amount);
            assert_eq!(
                bound,
                if kind == NativeJoinChargeKind::Work {
                    work
                } else {
                    storage
                }
            );
            assert_eq!(paid, expected_paid);
            assert_eq!(original.consumed(), expected_paid);
            assert_eq!(locus, expected_locus);
            assert_eq!(original.first_unpaid(), Some(denied));
            assert_eq!(original.first_unpaid_locus(), Some(locus));
            assert!(consumed.is_empty(), "unpaid ownership is not published");
        }
    });
}

#[test]
#[trace("FR-940-AC-67", "FR-940-AC-77")]
fn unavailable_root_cancellation_occurs_inside_the_original_join_and_consumption() {
    use crate::input_preparation::InputPreparationStop;
    use filament_contract_model::{CheckedTraversalBudgetError, NativeJoinCharge};
    use filament_exact::CancelCause;
    use std::sync::{
        atomic::{AtomicUsize, Ordering},
        Arc, OnceLock,
    };
    fixture(false, |bare| {
        let (setup, joined, setup_polls, joined_polls) = prefixes(bare);
        for (stop_at, source_input, expected_paid, expected_locus) in [
            (
                setup_polls + 2,
                true,
                NativeJoinCharge {
                    work: setup.work + 1,
                    storage: setup.storage,
                },
                phase_locus(),
            ),
            (joined_polls + 1, false, joined, phase_locus()),
            (
                joined_polls + 2,
                true,
                NativeJoinCharge {
                    work: joined.work + 1,
                    storage: joined.storage,
                },
                super::super::locus(0),
            ),
        ] {
            let handle = Arc::new(OnceLock::<Cancel>::new());
            let destination = Arc::clone(&handle);
            let seen = Arc::new(AtomicUsize::new(0));
            let observed = Arc::clone(&seen);
            let cancel = Cancel::observing(move || {
                if observed.fetch_add(1, Ordering::SeqCst) + 1 == stop_at as usize {
                    destination.get().unwrap().cancel(CancelCause::Deadline);
                }
            });
            handle.set(cancel.clone()).unwrap();
            let mut original = NativeJoinBudget::new(u64::MAX, u64::MAX);
            let (owner, keys) = prepare_owner(bare, &mut original, &cancel);
            assert_eq!(original.consumed(), setup);
            let mut consumed = BTreeSet::new();
            let failure = owner
                .consume_if_unavailable(
                    source_root(&owner),
                    &keys,
                    &mut consumed,
                    &mut InputPreparation::new(Some(&mut original), &cancel, phase_locus()),
                    false,
                )
                .unwrap_err();
            let InputPreparationStop::Native(CheckedTraversalBudgetError::Cancelled {
                cause,
                paid,
                locus,
            }) = native_stop(failure, source_input)
            else {
                panic!("original cancellation")
            };
            assert_eq!(cause, CancelCause::Deadline);
            assert_eq!(paid, expected_paid);
            assert_eq!(original.consumed(), expected_paid);
            assert_eq!(locus, expected_locus);
            assert_eq!(seen.load(Ordering::SeqCst), stop_at as usize);
            assert_eq!(original.first_unpaid(), None);
            assert!(consumed.is_empty());
        }
    });
}

#[test]
#[trace("FR-940-AC-67", "FR-940-AC-77")]
fn duplicate_model_comparison_uses_the_original_native_allowance() {
    use crate::input_preparation::InputPreparationStop;
    use filament_contract_model::{CheckedTraversalBudgetError, NativeJoinCharge};
    fixture(false, |bare| {
        let (setup, _, _, _) = prefixes(bare);
        let cancel = Cancel::new();
        let mut original = NativeJoinBudget::new(setup.work + 1, u64::MAX);
        let (owner, _) = prepare_owner(bare, &mut original, &cancel);
        let roots = owner.timed_model_nodes();
        let failure = crate::bare_timed::check_timed_model_owner(
            &roots[1],
            &roots[..1],
            &mut InputPreparation::new(Some(&mut original), &cancel, phase_locus()),
        )
        .unwrap_err();
        let InputPreparationStop::Native(CheckedTraversalBudgetError::Exhausted {
            paid,
            locus,
            bound,
            denied,
        }) = native_stop(failure, true)
        else {
            panic!("original comparison exhaustion")
        };
        assert_eq!(
            paid,
            NativeJoinCharge {
                work: setup.work + 1,
                // The original order index owns three headers and one scratch
                // header before its first fallible work charge.
                storage: setup.storage + 4
            }
        );
        assert_eq!(original.consumed(), paid);
        assert_eq!(bound, setup.work + 1);
        assert_eq!(
            denied.kind,
            filament_contract_model::NativeJoinChargeKind::Work
        );
        assert_eq!(denied.amount, 1);
        assert_eq!(
            locus,
            NativeJoinLocus {
                source: NativeJoinLocusSource::Package,
                form: "model-input-graph"
            }
        );
        assert_eq!(original.first_unpaid_locus(), Some(locus));
    });
}
