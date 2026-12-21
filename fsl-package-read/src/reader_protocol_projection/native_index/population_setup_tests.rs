// SPDX-License-Identifier: AGPL-3.0-or-later
//! Population preparation stops before allocating a projection request.
use super::*;
use crate::input_preparation::InputPreparationStop;
use filament_contract_model::{SelectedExactIdentities};
use filament_exact::{CancelCause, Stop};
use ix_trace_rs::trace;
use std::sync::Arc;

fn package() -> Arc<CheckedPackageV2> {
    let directory = crate::read::test_support::fspec_directory().unwrap();
    let fixture = "fixtures/positive-timed-clause-nodes.json";
    let value = serde_json::from_slice(
        &std::fs::read(
            directory
                .path()
                .join("proposals/checked-package-v2")
                .join(fixture),
        )
        .unwrap(),
    )
    .unwrap();
    crate::read::test_support::admitted_fixture(fixture, &value).unwrap()
}

fn locus() -> NativeJoinLocus {
    NativeJoinLocus {
        source: NativeJoinLocusSource::Package,
        form: "probability-expression-index",
    }
}

fn stop(error: InputPreparationFailure) -> InputPreparationStop {
    error
        .stop()
        .expect("retain the original preparation stop")
        .clone()
}

/// The setup's failure and how often it reached the slot request.
fn prepare(
    admitted: &CheckedPackageV2,
    storage: u64,
    setup: bool,
    cancel_setup: bool,
) -> (Option<InputPreparationFailure>, usize) {
    let bare = crate::BarePackage::new(admitted);
    let identities = SelectedExactIdentities::default();
    let equality = EqualityDecisions::default();
    let projections = ExactProjections::default();
    let bounds = filament_exact::Bounds::new(
        fsl_package_base::V2ReadLimits::fixture().value_limits(),
        filament_exact::Cancel::new(),
    );
    let storage = filament_exact::StorageBudget::new(filament_exact::StorageClass::Workspace, storage);
    let mut entered = 0;
    let failure = 'prepared: {
        let mut preparation = InputPreparation::new(&bounds, &storage, locus());
        if let Err(failure) = preparation.work(7) {
            break 'prepared Some(InputPreparationFailure::Stop(failure));
        }
        if let Err(failure) = InputPreparation::storage(&mut preparation, 3, 0) {
            break 'prepared Some(InputPreparationFailure::Stop(failure));
        }
        let rows = &admitted.resolved_graph().nodes;
        let graph = match WireGraph::try_with_operand_rows_native(
            rows.iter().map(|row| &row.node_id),
            &admitted.resolved_graph().operand_rows,
            &mut preparation,
        ) {
            Ok(graph) => graph,
            Err(error) => break 'prepared Some(error.into()),
        };
        let parameter = rows
            .iter()
            .position(|row| {
                admitted.node_kind(&row.node_id)
                    == Some(CheckedNodeKind::Value(ValueForm::Parameter))
            })
            .expect("the authentic admitted fixture has a parameter binder");
        let binders = vec![graph.keys()[parameter].clone()];
        let predicate = rows
            .iter()
            .position(|row| {
                row.body
                    .literal_read(&bounds, &storage)
                    .unwrap()
                    .is_some_and(|literal| {
                        matches!(
                            literal.value,
                            filament_contract_model::CheckedLiteralValue::Boolean(_)
                        )
                    })
            })
            .expect("the authentic admitted fixture has a Boolean predicate literal");
        let root = &graph.keys()[predicate];
        let context = RefCell::new(&mut preparation);
        let lookup = LookupPreparation::new(&context);
        let walker = BareWalker::new_with_retained_graph(
            admitted,
            &identities,
            &equality,
            &projections,
            &[],
            &graph,
            &lookup,
        )
        .unwrap();
        let outcome = if setup {
            if cancel_setup {
                bounds.cancel().cancel(CancelCause::Deadline);
            }
            walker
                .with_populations_prepared(&bare)
                .map(|_walker| {
                    // This is the same owned request setup that must remain
                    // unreachable after the original preparation stop.
                    entered += 1;
                    let request = SlotRequest {
                        root: root.clone(),
                        origin: format!("probabilistic {} expression 0", parameter),
                        binders: binders.clone(),
                        level_offset: 0,
                    };
                    assert_eq!(request.binders.len(), 1);
                    assert_eq!(request.binders[0], graph.keys()[parameter]);
                    assert_eq!(request.root, *root);
                })
                .err()
        } else {
            None
        };
        outcome
    };
    (failure, entered)
}

#[trace("FR-940-AC-39", "FR-940-AC-67")]
#[test]
fn population_setup_stops_on_the_storage_bound_before_slot_request() {
    let package = package();
    let admits = |storage: u64, setup: bool| {
        let (failure, entered) = prepare(&package, storage, setup, false);
        failure.is_none() && (!setup || entered == 1)
    };
    // The least bound the preparation admits, found by bisection: the bytes it
    // needs are the kernel's, never pinned here.
    let least = |setup: bool| {
        let (mut refused, mut admitted) = (0_u64, 1_u64 << 30);
        assert!(admits(admitted, setup));
        while admitted - refused > 1 {
            let middle = refused + (admitted - refused) / 2;
            if admits(middle, setup) {
                admitted = middle;
            } else {
                refused = middle;
            }
        }
        admitted
    };
    let prefix = least(false);
    let setup = least(true);
    assert!(setup >= prefix, "the setup needs at least its prefix");
    assert!(admits(setup, true), "a bound equal to the need admits");
    let (failure, entered) = prepare(&package, setup - 1, true, false);
    assert_eq!(entered, 0, "denied setup cannot construct SlotRequest");
    assert!(matches!(
        stop(failure.unwrap()),
        Stop::ValueLimit { .. } | Stop::Physical(_)
    ));
}

#[trace("FR-940-AC-39", "FR-940-AC-67")]
#[test]
fn population_setup_observes_original_deadline_before_slot_request() {
    let package = package();
    let (failure, entered) = prepare(&package, u64::MAX, true, true);
    assert_eq!(entered, 0, "cancelled setup cannot construct SlotRequest");
    assert_eq!(
        stop(failure.unwrap()),
        InputPreparationStop::Cancelled {
            cause: CancelCause::Deadline
        }
    );
}
