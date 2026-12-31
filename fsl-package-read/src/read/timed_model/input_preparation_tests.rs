// SPDX-License-Identifier: AGPL-3.0-or-later
//! Original-context controls over a strictly admitted timed graph.

use super::*;
use crate::bare_timed::probability::TimedReadContext;
use crate::input_preparation::{InputPreparation, InputPreparationStop};
use crate::{BarePackage, ProbabilityReadFailure};
use filament_contract_model::{
    CheckedNativeTraversalBudget, NativeJoinLocus, NativeJoinLocusSource,
};
use filament_exact::{CancelCause, Integer, Rational, Stop};
use ix_trace_rs::trace;
use std::sync::Arc;

type Resources = (filament_exact::Bounds, filament_exact::StorageBudget);

fn resources() -> Resources {
    fsl_package_base::V2ReadLimits::fixture().execution_resources(&filament_exact::Cancel::new())
}

fn deadline() -> Stop {
    Stop::Cancelled {
        cause: CancelCause::Deadline,
    }
}

// Reuse the already emitted, strictly read source/imported-model fixture.
// No producer model or identity is reconstructed by the selector tests.
fn membership_fixture<R>(
    original: &Resources,
    check: impl FnOnce(&BarePackage<'_>, &Resources) -> R,
) -> R {
    let packages = fsl_model_intake::package_input(
        [include_bytes!(concat!(
            env!("CARGO_MANIFEST_DIR"),
            "/../examples/config-version/model.semantic-ir.json"
        ))
        .as_slice()],
        &original.0,
        &original.1,
    )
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
        &original.0,
        &original.1,
    )
    .unwrap();
    let equality = crate::ReadEqualityRows::read(
        include_bytes!("../../source_model_availability/timed/fixtures/equality.json"),
        &admitted,
        &original.0,
        &original.1,
    )
    .unwrap();
    let bare = BarePackage::new(&admitted)
        .with_supply(
            crate::BareSupply {
                identities: &identities,
                equality: Some(&equality),
            },
            &original.0,
            &original.1,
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
    original: &Resources,
) -> Result<usize, ProbabilityReadFailure> {
    let subject = package_subject(bare);
    let mut preparation = InputPreparation::new(&original.0, &original.1, locus());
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
                    keys.key(&node.node_id, &original.0, &original.1).unwrap()
                        == keys
                            .key(&root.model, &original.0, &original.1)
                            .unwrap()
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
            keys
                .key(&actual.model, &original.0, &original.1)
                .unwrap(),
            keys
                .key(&subject, &original.0, &original.1)
                .unwrap()
        );
    }
    Ok(3)
}

#[trace("FR-940-AC-39", "FR-940-AC-67", "FR-230-AC-38")]
#[test]
fn probability_time_owner_selection_repeats_the_selected_owner() {
    let original = resources();
    membership_fixture(&original, |bare, original| {
        assert_eq!(select_repeated(bare, original).unwrap(), 3);
    });
}

#[trace("FR-940-AC-39", "FR-940-AC-67")]
#[test]
fn package_time_owner_membership_observes_the_original_cancellation() {
    let original = resources();
    membership_fixture(&original, |bare, original| {
        let mut preparation = InputPreparation::new(&original.0, &original.1, locus());
        let keys = self::keys(bare.package(), &mut preparation);
        let models = projection(bare.package(), &mut preparation).unwrap();
        original.0.cancel().cancel(CancelCause::Deadline);
        let context = TimedReadContext {
            roots: &models,
            keys: &keys,
            preparation: std::cell::RefCell::new(&mut preparation),
        };
        let subject = package_subject(bare);
        let mut first = None;
        for _ in 0..2 {
            let failure = bare.probability_timed_root(&subject, &context).unwrap_err();
            let stop = original_stop(failure);
            assert_eq!(stop, deadline());
            assert_eq!(*first.get_or_insert(stop.clone()), stop);
        }
    });
}

#[trace("FR-940-AC-6", "FR-940-AC-39", "FR-940-AC-67", "FR-230-AC-38")]
#[test]
fn package_time_owner_membership_rejects_foreign_ambiguous_and_missing_witnesses() {
    let original = resources();
    membership_fixture(&original, |bare, original| {
        let keys;
        let models;
        let subject;
        let selected;
        let without;
        let mut reversed;
        let foreign: Vec<_>;
        let duplicate;
        {
            let mut preparation = InputPreparation::new(&original.0, &original.1, locus());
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
                &original.0,
                &original.1,
            )
            .unwrap();
        let mut preparation = InputPreparation::new(&original.0, &original.1, locus());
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
    let original = resources();
    let mut preparation = InputPreparation::new(&original.0, &original.1, locus());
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

#[test]
#[trace("FR-940-AC-67")]
fn real_timed_package_wire_projection_reports_peak_and_wall() {
    let package = package();
    let graph = package.resolved_graph();
    let (bounds, storage) = resources();
    let mut budget = CheckedNativeTraversalBudget::new(&bounds, &storage);
    let mut projected = None;
    let started = std::time::Instant::now();
    let measured = allocation_counter::measure(|| {
        projected = Some(fsl_package_base::wire_id::WireGraph::try_with_operand_rows(
            graph.nodes.iter().map(|node| &node.node_id),
            &graph.operand_rows,
            &mut budget,
        ));
    });
    let elapsed = started.elapsed();
    let projected = projected
        .expect("the real timed package projection ran")
        .expect("the real timed package admits");
    assert_eq!(projected.keys().len(), graph.nodes.len());
    println!(
        "real timed package with_rows: nodes={}, allocations={}, peak_allocations={}, bytes={}, peak_bytes={}, wall_us={}",
        graph.nodes.len(),
        measured.count_total,
        measured.count_max,
        measured.bytes_total,
        measured.bytes_max,
        elapsed.as_micros()
    );
}

fn locus() -> NativeJoinLocus {
    NativeJoinLocus {
        source: NativeJoinLocusSource::Package,
        form: "timed-model-input",
    }
}

#[test]
#[trace("FR-940-AC-67")]
fn guard_families_projection_preserves_the_families_and_cancellation() {
    let package = crate::read::test_support::admitted_guard_family_witness().unwrap();
    let parts =
        aggregate(binding(&package.resolved_graph().nodes[94].body, "parts").unwrap()).unwrap();
    let project = |budget: &Resources| {
        let mut preparation = InputPreparation::new(&budget.0, &budget.1, locus());
        let funding = funding::Funding::new(&mut preparation);
        let result = project_guard_parts(parts, &funding);
        match funding.take_failure() {
            Some(failure) => Err(failure),
            None => result.map_err(TimedModelReadFailure::Shape),
        }
    };
    let full = resources();
    let expected = project(&full).unwrap();
    assert!(!expected[0].families.is_empty());
    assert_eq!(full.1.live(), 0, "the projection released its bytes");
    let cancelled = resources();
    cancelled.0.cancel().cancel(CancelCause::Deadline);
    assert!(matches!(
        project(&cancelled),
        Err(TimedModelReadFailure::Stopped(stop)) if stop == deadline()
    ));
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
    let plain = resources();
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
                let integer = |text: &str| Integer::from(text.parse::<i128>().unwrap());
                let expected = fsl_semantics::source::package_constraint(
                    filament_checked::model::timed::ClockId::from_index(index),
                    Vec::new(),
                    Vec::new(),
                    None,
                    op,
                    Rational::from_parts(
                        &integer(numerator),
                        &integer(denominator),
                        &plain.0,
                    )
                    .unwrap(),
                    bare.node_key(&constraint.metadata.node_id, &plain.0, &plain.1)
                        .unwrap()
                        .unwrap(),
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
fn repeated_probability_constraints_share_one_projection() {
    let package = package();
    let bare = BarePackage::new(&package);
    let original = resources();
    let keys = keys(&package, &mut InputPreparation::new(&original.0, &original.1, locus()));
    let models = projection(&package, &mut InputPreparation::new(&original.0, &original.1, locus())).unwrap();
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
    let count = read_constraints(
        &bare,
        &models,
        &keys,
        &mut InputPreparation::new(&original.0, &original.1, locus()),
    )
    .unwrap();
    assert!(count >= 3, "repeat real admitted constraints");
    let declared =
        TimedModelNodes::from_admitted(&package, &original.0, &original.1).unwrap();
    assert_eq!(
        models, declared,
        "funding preserves every admitted table and its declared order"
    );
}

#[trace("FR-940-AC-39", "FR-940-AC-67")]
#[test]
fn timed_projection_and_repeated_constraint_reads_observe_cancellation() {
    let package = package();
    let bare = BarePackage::new(&package);
    let original = resources();
    let keys = keys(&package, &mut InputPreparation::new(&original.0, &original.1, locus()));
    let models = projection(&package, &mut InputPreparation::new(&original.0, &original.1, locus())).unwrap();
    for in_projection in [true, false] {
        let cancelled = resources();
        cancelled.0.cancel().cancel(CancelCause::Deadline);
        let mut preparation = InputPreparation::new(&cancelled.0, &cancelled.1, locus());
        if in_projection {
            assert!(matches!(
                projection(&package, &mut preparation),
                Err(TimedModelReadFailure::Stopped(stop)) if stop == deadline()
            ));
        } else {
            assert_eq!(
                original_stop(
                    read_constraints(&bare, &models, &keys, &mut preparation)
                        .expect_err("cancellation stops the original read")
                ),
                deadline()
            );
        }
    }
}
