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
    atomic::{AtomicBool, AtomicUsize, Ordering},
    Arc, OnceLock,
};

// Reuse the already emitted, strictly read source/imported-model fixture.
// No producer model or identity is reconstructed by the selector tests.
fn membership_fixture<R>(
    original: &mut NativeJoinBudget,
    check: impl FnOnce(&BarePackage<'_>, &mut NativeJoinBudget) -> R,
) -> R {
    let packages = fsl_model_intake::package_input([include_bytes!(concat!(
        env!("CARGO_MANIFEST_DIR"),
        "/../examples/config-version/model.semantic-ir.json"
    ))
    .as_slice()])
    .unwrap();
    let limits = fsl_package_base::V2ReadLimits::bounded(1 << 24);
    let admitted = crate::package_admission::admit_checked_package(
        include_bytes!("../../source_model_availability/timed/fixtures/package.json"),
        &packages,
        limits,
    )
    .unwrap();
    let identities = crate::ReadIdentityRows::read(
        include_bytes!("../../source_model_availability/timed/fixtures/identities.json"),
        &admitted,
        original,
    )
    .unwrap();
    let equality = crate::ReadEqualityRows::read(
        include_bytes!("../../source_model_availability/timed/fixtures/equality.json"),
        &admitted,
    )
    .unwrap();
    let bare = BarePackage::new(&admitted)
        .with_supply(
            crate::BareSupply {
                identities: &identities,
                equality: Some(&equality),
            },
            original,
        )
        .unwrap();
    check(&bare, original)
}

fn package_subject(bare: &BarePackage<'_>) -> CheckedNodeId {
    bare.package()
        .resolved_graph()
        .nodes
        .iter()
        .find(|node| matches!(&node.owner, Some(CheckedNodeOwner::ModelRoot { .. })))
        .expect("the original selected package root")
        .node_id
        .clone()
}

fn select_repeated(
    bare: &BarePackage<'_>,
    original: &mut NativeJoinBudget,
    cancel: &Cancel,
) -> Result<usize, ProbabilityReadFailure> {
    let subject = package_subject(bare);
    let mut preparation = InputPreparation::new(Some(original), cancel, locus());
    let keys = keys(bare.package(), &mut preparation);
    let models = projection(bare.package(), &mut preparation).unwrap();
    let expected = models
        .iter()
        .find(|root| {
            bare.package().node_kind(&root.model)
                == Some(filament_contract_model::CheckedNodeKind::Model(
                    filament_contract_model::ModelForm::ObjectType,
                ))
                && bare.package().resolved_graph().nodes.iter().any(|node| {
                    keys.key(&node.node_id).unwrap() == keys.key(&root.model).unwrap()
                        && matches!(&node.owner, Some(CheckedNodeOwner::Model { .. }))
                })
        })
        .expect("the real imported timed model");
    let context = TimedReadContext {
        roots: &models,
        keys: &keys,
        preparation: std::cell::RefCell::new(&mut preparation),
    };
    for _ in 0..3 {
        let actual = bare
            .probability_timed_root(&subject, &context)?
            .expect("one selected owner");
        assert_eq!(actual, expected);
        assert_ne!(
            keys.key(&actual.model).unwrap(),
            keys.key(&subject).unwrap()
        );
    }
    Ok(3)
}

#[trace("FR-940-AC-39", "FR-940-AC-67", "FR-230-AC-38")]
#[test]
fn probability_time_owner_selection_preserves_original_work_and_storage() {
    let cancel = Cancel::new();
    let mut original = NativeJoinBudget::new(u64::MAX, u64::MAX);
    membership_fixture(&mut original, |bare, original| {
        assert_eq!(select_repeated(bare, original, &cancel).unwrap(), 3);
    });
    let required = original.consumed();
    assert!(required.work > 0 && required.storage > 0);
    for (work, storage, kind) in [
        (required.work, required.storage, None),
        (
            required.work - 1,
            required.storage,
            Some(filament_contract_model::NativeJoinChargeKind::Work),
        ),
        (
            required.work,
            required.storage - 1,
            Some(filament_contract_model::NativeJoinChargeKind::Storage),
        ),
    ] {
        let mut original = NativeJoinBudget::new(work, storage);
        membership_fixture(&mut original, |bare, original| {
            let result = select_repeated(bare, original, &cancel);
            if let Some(kind) = kind {
                let InputPreparationStop::Native(CheckedTraversalBudgetError::Exhausted {
                    paid,
                    denied,
                    bound,
                    locus: actual_locus,
                }) = original_stop(result.expect_err("the exact first unpaid selector charge"))
                else {
                    panic!("original typed exhaustion")
                };
                assert_eq!(denied.kind, kind);
                assert_eq!(paid, original.consumed());
                assert_eq!(original.first_unpaid(), Some(denied));
                assert_eq!(original.first_unpaid_locus(), Some(actual_locus));
                // The canonical graph owns its comparisons and working allocation.
                assert_eq!(
                    actual_locus,
                    NativeJoinLocus {
                        source: NativeJoinLocusSource::Package,
                        form: "model-input-graph",
                    }
                );
                let paid_amount = match kind {
                    filament_contract_model::NativeJoinChargeKind::Work => paid.work,
                    filament_contract_model::NativeJoinChargeKind::Storage => paid.storage,
                };
                assert_eq!(
                    bound,
                    match kind {
                        filament_contract_model::NativeJoinChargeKind::Work => work,
                        filament_contract_model::NativeJoinChargeKind::Storage => storage,
                    }
                );
                assert!(u128::from(paid_amount) + denied.amount > u128::from(bound));
            } else {
                assert_eq!(result.unwrap(), 3);
                assert_eq!(original.consumed(), required);
            }
        });
    }
}

#[trace("FR-940-AC-39", "FR-940-AC-67")]
#[test]
fn package_time_owner_membership_observes_the_original_seventeenth_poll() {
    let mut original = NativeJoinBudget::new(u64::MAX, u64::MAX);
    membership_fixture(&mut original, |bare, original| {
        let retained = Arc::new(OnceLock::<Cancel>::new());
        let weak = Arc::downgrade(&retained);
        let polls = Arc::new(AtomicUsize::new(0));
        let seen = Arc::clone(&polls);
        let armed = Arc::new(AtomicBool::new(false));
        let active = Arc::clone(&armed);
        let cancel = Cancel::observing(move || {
            if active.load(Ordering::SeqCst) && seen.fetch_add(1, Ordering::SeqCst) + 1 == 17 {
                weak.upgrade()
                    .unwrap()
                    .get()
                    .unwrap()
                    .cancel(CancelCause::Deadline);
            }
        });
        retained.set(cancel.clone()).unwrap();
        let before;
        let keys;
        let models;
        let subject;
        let mut first;
        {
            before = original.consumed();
            let mut preparation = InputPreparation::new(Some(original), &cancel, locus());
            keys = self::keys(bare.package(), &mut preparation);
            models = projection(bare.package(), &mut preparation).unwrap();
            armed.store(true, Ordering::SeqCst);
            let context = TimedReadContext {
                roots: &models,
                keys: &keys,
                preparation: std::cell::RefCell::new(&mut preparation),
            };
            subject = package_subject(bare);
            first = None;
            for _ in 0..2 {
                let failure = bare.probability_timed_root(&subject, &context).unwrap_err();
                let stop = original_stop(failure);
                let InputPreparationStop::Native(CheckedTraversalBudgetError::Cancelled {
                    cause: CancelCause::Deadline,
                    ..
                }) = stop
                else {
                    panic!("the original deadline")
                };
                assert_eq!(*first.get_or_insert(stop), stop);
                assert_eq!(
                    polls.load(Ordering::SeqCst),
                    17,
                    "no eighteenth poll or fallback"
                );
            }
        }
        let InputPreparationStop::Native(CheckedTraversalBudgetError::Cancelled { paid, .. }) =
            first.unwrap()
        else {
            unreachable!()
        };
        assert_eq!(original.consumed(), paid);
        assert!(original.consumed().work > before.work);
        assert_eq!(original.first_unpaid(), None);
    });
}

#[trace("FR-940-AC-6", "FR-940-AC-39", "FR-940-AC-67", "FR-230-AC-38")]
#[test]
fn package_time_owner_membership_rejects_foreign_ambiguous_and_missing_witnesses() {
    let mut original = NativeJoinBudget::new(u64::MAX, u64::MAX);
    membership_fixture(&mut original, |bare, original| {
        let cancel = Cancel::new();
        let keys;
        let models;
        let subject;
        let selected;
        let without;
        let mut reversed;
        let foreign: Vec<_>;
        let duplicate;
        {
            let mut preparation = InputPreparation::new(Some(original), &cancel, locus());
            keys = self::keys(bare.package(), &mut preparation);
            models = projection(bare.package(), &mut preparation).unwrap();
            subject = package_subject(bare);
            selected = {
                let context = TimedReadContext {
                    roots: &models,
                    keys: &keys,
                    preparation: std::cell::RefCell::new(&mut preparation),
                };
                let selected = bare
                    .probability_timed_root(&subject, &context)
                    .unwrap()
                    .unwrap();
                let selected = selected.clone();
                without = BarePackage::new(bare.package());
                assert!(matches!(
                    without.probability_timed_root(&subject, &context),
                    Err(ProbabilityReadFailure::Form(
                        crate::BareClauseRefusal::Selection(crate::BareSelectionFailure::Identity(
                            crate::IdentityWitnessRefusal::Missing
                        ))
                    ))
                ));
                assert_eq!(
                    without
                        .probability_timed_root(&selected.model, &context)
                        .unwrap(),
                    Some(&selected)
                );
                selected
            };
            reversed = models.clone();
            reversed.reverse();
            {
                let context = TimedReadContext {
                    roots: &reversed,
                    keys: &keys,
                    preparation: std::cell::RefCell::new(&mut preparation),
                };
                assert_eq!(
                    bare.probability_timed_root(&subject, &context).unwrap(),
                    Some(&selected)
                );
            }

            foreign = models
                .iter()
                .filter(|root| root.model != selected.model)
                .cloned()
                .collect();
            assert!(
                !foreign.is_empty(),
                "a distinct authenticated source owner exists"
            );
            {
                let context = TimedReadContext {
                    roots: &foreign,
                    keys: &keys,
                    preparation: std::cell::RefCell::new(&mut preparation),
                };
                assert!(
                    bare.probability_timed_root(&subject, &context)
                        .unwrap()
                        .is_none()
                );
                assert!(matches!(
                    without.probability_timed_root(&selected.model, &context),
                    Err(ProbabilityReadFailure::Form(
                        crate::BareClauseRefusal::Selection(crate::BareSelectionFailure::Identity(
                            crate::IdentityWitnessRefusal::Missing
                        ))
                    ))
                ));
            }

            // Duplicate offered projections are an internal seam, not a newly admitted wire.
            duplicate = [selected.clone(), selected.clone()];
            {
                let context = TimedReadContext {
                    roots: &duplicate,
                    keys: &keys,
                    preparation: std::cell::RefCell::new(&mut preparation),
                };
                assert!(
                    bare.probability_timed_root(&subject, &context)
                        .unwrap()
                        .is_none()
                );
                assert!(
                    without
                        .probability_timed_root(&selected.model, &context)
                        .unwrap()
                        .is_none()
                );
            }
            {
                let context = TimedReadContext {
                    roots: &[],
                    keys: &keys,
                    preparation: std::cell::RefCell::new(&mut preparation),
                };
                assert!(
                    bare.probability_timed_root(&subject, &context)
                        .unwrap()
                        .is_none()
                );
            }
        }

        // Untrusted in-process rows must fail their join, never become authority.
        let supplied = bare.supply().unwrap().identities;
        let mut declarations = supplied.declarations().to_vec();
        declarations[0].selected_document = "example/not-selected".into();
        let invalid_rows = crate::ReadIdentityRows::of_rows(
            bare.package(),
            declarations,
            supplied.fields().to_vec(),
            supplied.source_records().to_vec(),
            supplied.source_unions().to_vec(),
        );
        let invalid = BarePackage::new(bare.package())
            .with_supply(
                crate::BareSupply {
                    identities: &invalid_rows,
                    equality: None,
                },
                original,
            )
            .unwrap();
        let mut preparation = InputPreparation::new(Some(original), &cancel, locus());
        let context = TimedReadContext {
            roots: &models,
            keys: &keys,
            preparation: std::cell::RefCell::new(&mut preparation),
        };
        assert!(matches!(
            invalid.probability_timed_root(&subject, &context),
            Err(ProbabilityReadFailure::Form(
                crate::BareClauseRefusal::Selection(crate::BareSelectionFailure::Identity(
                    crate::IdentityWitnessRefusal::Unknown
                ))
            ))
        ));
        assert_eq!(
            invalid
                .probability_timed_root(&selected.model, &context)
                .unwrap(),
            Some(&selected)
        );
    });
}

#[trace("FR-940-AC-39", "FR-940-AC-67", "FR-230-AC-32")]
#[test]
fn probability_constraints_preserve_over_slots_and_collection_boundaries() {
    let package = package();
    let bare = BarePackage::new(&package);
    let cancel = Cancel::new();
    let mut original = NativeJoinBudget::new(u64::MAX, u64::MAX);
    let mut preparation = InputPreparation::new(Some(&mut original), &cancel, locus());
    let keys = keys(&package, &mut preparation);
    let models = projection(&package, &mut preparation).unwrap();
    assert!(read_constraints(&bare, &models, &keys, &mut preparation).unwrap() >= 3);
    let (root_index, constraint_index) = models
        .iter()
        .enumerate()
        .find_map(|(root_index, root)| {
            root.constraints
                .iter()
                .enumerate()
                .find_map(|(constraint_index, constraint)| {
                    let CheckedConstraintTarget::Place { place, slots, .. } = &constraint.target
                    else {
                        return None;
                    };
                    (slots.is_empty()
                        && root.clock_places.iter().any(|entry| {
                            entry.metadata.node_id == *place
                                && !entry
                                    .path
                                    .iter()
                                    .any(|step| matches!(step, ClockPathStep::Slot { .. }))
                        }))
                    .then_some((root_index, constraint_index))
                })
        })
        .expect("a real scalar clock constraint");
    let root = &models[root_index];
    let constraint = &root.constraints[constraint_index];
    let CheckedConstraintTarget::Place { owner, .. } = &constraint.target else {
        unreachable!()
    };
    let assert_pending = |failure: ProbabilityReadFailure| {
        let ProbabilityReadFailure::Form(crate::BareClauseRefusal::Pending { fact, node }) =
            failure
        else {
            panic!("an unsupported original clock target")
        };
        assert_eq!(fact, "probabilistic-clock-predicate");
        assert_eq!(node, constraint.metadata.node_id);
    };
    {
        let context = TimedReadContext {
            roots: &models,
            keys: &keys,
            preparation: std::cell::RefCell::new(&mut preparation),
        };
        assert_pending(
            bare.probability_clock_constraint(
                &root.model,
                &root.model,
                &constraint.metadata.node_id,
                &context,
            )
            .unwrap_err(),
        );
    }
    let mut with_slots = models.clone();
    let CheckedConstraintTarget::Place { slots, .. } =
        &mut with_slots[root_index].constraints[constraint_index].target
    else {
        unreachable!()
    };
    slots.push(owner.clone());
    {
        let context = TimedReadContext {
            roots: &with_slots,
            keys: &keys,
            preparation: std::cell::RefCell::new(&mut preparation),
        };
        assert_pending(
            bare.probability_clock_constraint(
                &root.model,
                owner,
                &constraint.metadata.node_id,
                &context,
            )
            .unwrap_err(),
        );
    }
    let collection = root
        .clock_places
        .iter()
        .find(|place| {
            place
                .path
                .iter()
                .any(|step| matches!(step, ClockPathStep::Slot { .. }))
        })
        .expect("the admitted root has a collection place");
    // Offered projection seams retain rejection; these edits are not admitted wires.
    let mut with_collection = models.clone();
    let CheckedConstraintTarget::Place { place, .. } =
        &mut with_collection[root_index].constraints[constraint_index].target
    else {
        unreachable!()
    };
    *place = collection.metadata.node_id.clone();
    let context = TimedReadContext {
        roots: &with_collection,
        keys: &keys,
        preparation: std::cell::RefCell::new(&mut preparation),
    };
    assert_pending(
        bare.probability_clock_constraint(
            &root.model,
            owner,
            &constraint.metadata.node_id,
            &context,
        )
        .unwrap_err(),
    );
}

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
