// SPDX-License-Identifier: AGPL-3.0-or-later
//! Original-context controls over a strictly admitted timed graph.

use super::*;
use crate::bare_timed::probability::TimedReadContext;
use crate::input_preparation::{InputPreparation, InputPreparationStop};
use crate::{BarePackage, ProbabilityReadFailure};
use filament_contract_model::{
    CheckedTraversalBudgetError, NativeJoinBudget, NativeJoinLocus, NativeJoinLocusSource,
};
use filament_exact::{Cancel, CancelCause};
use ix_trace_rs::trace;
use std::sync::{
    atomic::{AtomicUsize, Ordering},
    Arc, OnceLock,
};

fn package() -> Arc<CheckedPackageV2> {
    let directory = crate::read::tests::fspec_directory();
    let fixture = "fixtures/positive-timed-clause-nodes.json";
    let path = directory
        .path()
        .join("proposals/checked-package-v2")
        .join(fixture);
    let value = serde_json::from_slice(&std::fs::read(path).unwrap()).unwrap();
    crate::read::tests::admitted_fixture(fixture, &value)
}

fn locus() -> NativeJoinLocus {
    NativeJoinLocus {
        source: NativeJoinLocusSource::Package,
        form: "timed-model-input",
    }
}

#[test]
#[trace("FR-940-AC-67")]
fn guard_families_projection_preserves_exact_work_storage_and_cancellation() {
    let package = crate::read::test_support::admitted_guard_family_witness().unwrap();
    let parts =
        aggregate(binding(&package.resolved_graph().nodes[94].body, "parts").unwrap()).unwrap();
    let project = |budget: &mut NativeJoinBudget, cancel: &Cancel| {
        let mut preparation = InputPreparation::new(Some(budget), cancel, locus());
        let funding = funding::Funding::new(&mut preparation);
        let result = project_guard_parts(parts, &funding);
        match funding.take_failure() {
            Some(failure) => Err(failure),
            None => result.map_err(TimedModelReadFailure::Shape),
        }
    };
    let cancel = Cancel::new();
    let mut full = NativeJoinBudget::new(u64::MAX, u64::MAX);
    let expected = project(&mut full, &cancel).unwrap();
    assert!(!expected[0].families.is_empty());
    let required = full.consumed();
    assert!(required.work > 0 && required.storage > 0);
    let mut exact = NativeJoinBudget::new(required.work, required.storage);
    assert_eq!(project(&mut exact, &cancel).unwrap(), expected);
    assert_eq!(exact.consumed(), required);
    for (work, storage, kind) in [
        (
            required.work - 1,
            required.storage,
            filament_contract_model::NativeJoinChargeKind::Work,
        ),
        (
            required.work,
            required.storage - 1,
            filament_contract_model::NativeJoinChargeKind::Storage,
        ),
    ] {
        let mut bounded = NativeJoinBudget::new(work, storage);
        let Err(TimedModelReadFailure::Stopped(InputPreparationStop::Native(
            CheckedTraversalBudgetError::Exhausted {
                bound,
                paid,
                denied,
                locus: actual_locus,
                ..
            },
        ))) = project(&mut bounded, &cancel)
        else {
            panic!("original first unpaid family traversal charge");
        };
        assert_eq!(denied.kind, kind);
        assert_eq!(paid, bounded.consumed());
        assert_eq!(actual_locus, locus());
        let admitted = match kind {
            filament_contract_model::NativeJoinChargeKind::Work => paid.work,
            filament_contract_model::NativeJoinChargeKind::Storage => paid.storage,
        };
        let (configured, measured) = match kind {
            filament_contract_model::NativeJoinChargeKind::Work => (work, required.work),
            filament_contract_model::NativeJoinChargeKind::Storage => (storage, required.storage),
        };
        assert_eq!(bound, configured);
        assert_eq!(u128::from(admitted) + denied.amount, u128::from(measured));
    }
    let cancelled = Cancel::new();
    cancelled.cancel(CancelCause::Deadline);
    let mut budget = NativeJoinBudget::new(u64::MAX, u64::MAX);
    assert!(matches!(
        project(&mut budget, &cancelled),
        Err(TimedModelReadFailure::Stopped(
            InputPreparationStop::Native(CheckedTraversalBudgetError::Cancelled {
                cause: CancelCause::Deadline, locus: actual_locus,
                ..
            })
        ))
        if actual_locus == locus()
    ));
    assert_eq!(
        budget.consumed(),
        filament_contract_model::NativeJoinCharge::default()
    );
}

fn keys(
    package: &CheckedPackageV2,
    preparation: &mut InputPreparation<'_>,
) -> fsl_package_base::wire_id::WireGraph {
    let graph = package.resolved_graph();
    fsl_package_base::wire_id::WireGraph::try_with_operand_rows_native(
        graph.nodes.iter().map(|node| &node.node_id),
        &graph.operand_rows,
        preparation,
    )
    .unwrap()
}

fn projection(
    package: &CheckedPackageV2,
    preparation: &mut InputPreparation<'_>,
) -> Result<Vec<TimedModelNodes>, TimedModelReadFailure> {
    TimedModelNodes::from_admitted_funded(package, preparation)
}

fn original_stop(error: ProbabilityReadFailure) -> InputPreparationStop {
    use crate::input_preparation::InputPreparationFailure;
    match error {
        ProbabilityReadFailure::Preparation(InputPreparationFailure::Stop(stop))
        | ProbabilityReadFailure::Preparation(InputPreparationFailure::Graph(
            fsl_package_base::wire_id::NativeWireGraphError::Funding(stop),
        )) => stop,
        other => panic!("the original typed read stop survives: {other:?}"),
    }
}

fn read_constraints(
    bare: &BarePackage<'_>,
    models: &[TimedModelNodes],
    keys: &fsl_package_base::wire_id::WireGraph,
    preparation: &mut InputPreparation<'_>,
) -> Result<usize, ProbabilityReadFailure> {
    let context = TimedReadContext {
        roots: models,
        keys,
        preparation: std::cell::RefCell::new(preparation),
    };
    let mut count = 0;
    for _ in 0..3 {
        for root in models {
            for constraint in &root.constraints {
                let CheckedConstraintTarget::Place {
                    place,
                    owner,
                    slots,
                } = &constraint.target
                else {
                    continue;
                };
                if !slots.is_empty() {
                    continue;
                }
                let Some(index) = root.clock_places.iter().position(|entry| {
                    entry.metadata.node_id == *place
                        && !entry
                            .path
                            .iter()
                            .any(|step| matches!(step, ClockPathStep::Slot { .. }))
                }) else {
                    continue;
                };
                let read = bare.probability_clock_constraint(
                    &root.model,
                    owner,
                    &constraint.metadata.node_id,
                    &context,
                )?;
                let (numerator, denominator) = constraint.bound.split_once('/').unwrap();
                let op = match constraint.comparison {
                    ClockComparison::Lt => filament_checked::model::task::ClockOp::Less,
                    ClockComparison::Le => filament_checked::model::task::ClockOp::LessOrEqual,
                    ClockComparison::Eq => filament_checked::model::task::ClockOp::Equal,
                    ClockComparison::Ge => filament_checked::model::task::ClockOp::GreaterOrEqual,
                    ClockComparison::Gt => filament_checked::model::task::ClockOp::Greater,
                };
                let expected = fsl_semantics::source::package_constraint(
                    filament_checked::model::timed::ClockId::from_index(index),
                    Vec::new(),
                    Vec::new(),
                    None,
                    op,
                    Rational::new(numerator.parse().unwrap(), denominator.parse().unwrap())
                        .unwrap(),
                    bare.node_key(&constraint.metadata.node_id).unwrap(),
                    None,
                );
                assert_eq!(
                    read, expected,
                    "the original declared place index is preserved"
                );
                count += 1;
            }
        }
    }
    Ok(count)
}

#[trace("FR-940-AC-39", "FR-940-AC-67")]
#[test]
fn repeated_probability_constraints_share_one_projection_and_original_cumulative_boundary() {
    let package = package();
    let bare = BarePackage::new(&package);
    let cancel = Cancel::new();
    let mut original = NativeJoinBudget::new(u64::MAX, u64::MAX);
    let keys = keys(
        &package,
        &mut InputPreparation::new(Some(&mut original), &cancel, locus()),
    );
    let models = projection(
        &package,
        &mut InputPreparation::new(Some(&mut original), &cancel, locus()),
    )
    .unwrap();
    for root in &models {
        let wire = package
            .resolved_graph()
            .nodes
            .iter()
            .find(|node| node.node_id == root.metadata.node_id)
            .unwrap();
        let CheckedTerm::Aggregate { members, .. } = &wire.body else {
            panic!("admitted timed root");
        };
        let places = members
            .iter()
            .find_map(|member| match member {
                CheckedTerm::Binding { name, value, .. } if name.as_ref() == "clock_places" => {
                    Some(value.as_ref())
                }
                _ => None,
            })
            .unwrap();
        let CheckedTerm::Aggregate { members, .. } = places else {
            panic!("admitted place list");
        };
        let declared: Vec<_> = members
            .iter()
            .map(|member| match member {
                CheckedTerm::Reference { target } => target,
                _ => panic!("admitted place identity"),
            })
            .collect();
        let projected: Vec<_> = root
            .clock_places
            .iter()
            .map(|place| &place.metadata.node_id)
            .collect();
        assert_eq!(projected,declared,"ClockId follows the authenticated root list, independently of graph-index or name order");
    }
    let projection_work = original.consumed().work;
    let count = read_constraints(
        &bare,
        &models,
        &keys,
        &mut InputPreparation::new(Some(&mut original), &cancel, locus()),
    )
    .unwrap();
    assert!(count >= 3, "repeat real admitted constraints");
    let required = original.consumed().work;
    assert!(required > projection_work);
    let declared = TimedModelNodes::from_admitted(&package).unwrap();
    assert_eq!(
        models, declared,
        "funding preserves every admitted table and its declared order"
    );
    for bound in [required, required - 1] {
        let mut original = NativeJoinBudget::new(bound, u64::MAX);
        let mut preparation = InputPreparation::new(Some(&mut original), &cancel, locus());
        let keys = self::keys(&package, &mut preparation);
        let models = projection(&package, &mut preparation).unwrap();
        let result = read_constraints(&bare, &models, &keys, &mut preparation);
        if bound == required {
            assert_eq!(result.unwrap(), count);
            assert_eq!(original.consumed().work, required);
        } else {
            let InputPreparationStop::Native(CheckedTraversalBudgetError::Exhausted {
                bound: actual,
                paid,
                denied,
                ..
            }) = original_stop(result.expect_err("the first unpaid constraint step stops"))
            else {
                panic!("the exact native work boundary is retained");
            };
            assert_eq!(actual, bound);
            assert_eq!(paid, original.consumed());
            assert!(u128::from(paid.work) + denied.amount > u128::from(bound));
        }
    }
}

#[trace("FR-940-AC-39", "FR-940-AC-67")]
#[test]
fn timed_projection_and_repeated_constraint_reads_observe_mid_read_cancellation() {
    let package = package();
    let bare = BarePackage::new(&package);
    let mut original = NativeJoinBudget::new(u64::MAX, u64::MAX);
    let cancel = Cancel::new();
    let keys = keys(
        &package,
        &mut InputPreparation::new(Some(&mut original), &cancel, locus()),
    );
    let models = projection(
        &package,
        &mut InputPreparation::new(Some(&mut original), &cancel, locus()),
    )
    .unwrap();
    for in_projection in [true, false] {
        let retained = Arc::new(OnceLock::<Cancel>::new());
        let weak = Arc::downgrade(&retained);
        let polls = Arc::new(AtomicUsize::new(0));
        let observed = Arc::clone(&polls);
        let cancel = Cancel::observing(move || {
            if observed.fetch_add(1, Ordering::SeqCst) + 1 == 17 {
                weak.upgrade()
                    .unwrap()
                    .get()
                    .unwrap()
                    .cancel(CancelCause::Deadline);
            }
        });
        retained.set(cancel.clone()).unwrap();
        let mut original = NativeJoinBudget::new(u64::MAX, u64::MAX);
        let mut preparation = InputPreparation::new(Some(&mut original), &cancel, locus());
        if in_projection {
            assert!(matches!(
                projection(&package, &mut preparation),
                Err(TimedModelReadFailure::Stopped(
                    InputPreparationStop::Native(CheckedTraversalBudgetError::Cancelled {
                        cause: CancelCause::Deadline,
                        ..
                    })
                ))
            ));
        } else {
            assert!(matches!(
                original_stop(
                    read_constraints(&bare, &models, &keys, &mut preparation)
                        .expect_err("mid-read cancellation stops the original read")
                ),
                InputPreparationStop::Native(CheckedTraversalBudgetError::Cancelled {
                    cause: CancelCause::Deadline,
                    ..
                })
            ));
        }
        assert_eq!(
            polls.load(Ordering::SeqCst),
            17,
            "no operation continues after the observing stop"
        );
        assert!(
            original.consumed().work > 0,
            "the admitted paid prefix survives cancellation"
        );
    }
}
