// SPDX-License-Identifier: AGPL-3.0-or-later
//! Original std descriptor factories through the SAME canonical adapter.
//! These controls do not qualify the full Reader or first-state constructor.

use super::super::admission::ProjectionStop;
use super::super::origins::LogicalOriginRetention;
use super::{BaselineRoots, NativeValues};
use filament_exact::{Cancel, NodeKey, PathSegment, ReservationDenied, ValueType};
use fsl_foundation::budget::{admit_exact_type_copy, BudgetStop, DiagnosticBudget};
use ix_trace_rs::trace;
use std::sync::Arc;

fn descriptor(kind: usize) -> ValueType {
    match kind {
        0 => ValueType::option(ValueType::Boolean),
        1 => ValueType::collection(filament_exact::CollectionType::new(
            filament_exact::CollectionKind::Sequence,
            ValueType::Boolean,
            None,
        )),
        2 => ValueType::map(
            filament_exact::MapType::new(ValueType::Boolean, ValueType::Boolean, None)
                .expect("original native leaf map key"),
        ),
        _ => unreachable!(),
    }
}

#[trace("FR-226-AC-13")]
#[test]
fn controlled_descriptor_next_copy_matches_an_independently_known_native_root() {
    for kind in 0..3 {
        let mut deltas = Vec::new();
        for construct in [false, true] {
            let owner = DiagnosticBudget::new(
                100_000_000,
                super::super::source_tests::LIMITS,
                &Cancel::new(),
            );
            let mut native = NativeValues::new(&owner);
            let value = if construct {
                native
                    .with_copy_inputs(|budget| {
                        budget.construct_type_input(&mut |budget| {
                            filament_exact::Reservation::reserve(budget, 256 + 8)?;
                            Ok(descriptor(kind))
                        })
                    })
                    .expect("actual controlled descriptor adapter")
                    .expect("same native factory")
            } else {
                let value = descriptor(kind);
                native
                    .retained
                    .borrowed_type(&value)
                    .expect("independent original borrowed descriptor backing");
                value
            };
            let before = owner.usage();
            let copied = native
                .with_copy_inputs(|budget| {
                    admit_exact_type_copy(&value, budget, &mut || ReservationDenied, &mut || {
                        ReservationDenied
                    })?;
                    Ok::<_, ReservationDenied>(value.clone())
                })
                .expect("actual native copy adapter")
                .expect("original shallow descriptor Clone");
            match (&value, &copied) {
                (ValueType::Option(left), ValueType::Option(right)) => {
                    assert!(Arc::ptr_eq(left, right))
                }
                (ValueType::Collection(left), ValueType::Collection(right)) => {
                    assert!(Arc::ptr_eq(left, right))
                }
                (ValueType::Map(left), ValueType::Map(right)) => assert!(Arc::ptr_eq(left, right)),
                _ => panic!("original native descriptor variant preserved"),
            }
            let after = owner.usage();
            deltas.push((
                after.retained_bytes - before.retained_bytes,
                after.work_units - before.work_units,
            ));
        }
        assert_eq!(
            deltas[0], deltas[1],
            "next real copy must not repay controlled constructor's descriptor payload"
        );
    }
}

fn baseline<'a>(types: &'a [&'a ValueType]) -> BaselineRoots<'a> {
    BaselineRoots {
        contracts: &[],
        references: &[],
        enum_members: &[],
        states: &[],
        origin_environments: &[],
        origin_indices: &[],
        origin_writes: &[],
        fields: &[],
        values: &[],
        types,
        nodes: &[],
        origins: &[],
    }
}

#[trace("FR-226-AC-13")]
#[test]
fn controlled_descriptor_root_pins_once_keeps_known_children_and_releases_on_gc() {
    let owner = DiagnosticBudget::new(
        100_000_000,
        super::super::source_tests::LIMITS,
        &Cancel::new(),
    );
    let mut native = NativeValues::new(&owner);
    let mut origins = LogicalOriginRetention::new(&owner);
    let input = ValueType::option(ValueType::Boolean);
    let mut probe = None;
    let constructed = native
        .with_copy_inputs(|budget| {
            budget.construct_type_input(&mut |budget| {
                admit_exact_type_copy(&input, budget, &mut || ReservationDenied, &mut || {
                    ReservationDenied
                })?;
                let copied = input.clone();
                filament_exact::Reservation::reserve(budget, 256 + 8)?;
                let output = ValueType::option(copied);
                let ValueType::Option(root) = &output else {
                    unreachable!()
                };
                probe = Some(Arc::downgrade(root));
                Ok(output)
            })
        })
        .expect("actual canonical descriptor adapter")
        .expect("original native factory");
    let ValueType::Option(root) = &constructed else {
        panic!("original Option factory")
    };
    assert_eq!(
        Arc::strong_count(root),
        2,
        "actual output handle plus ONE ledger pin"
    );
    let ValueType::Option(child) = root.as_ref() else {
        panic!("original copied descriptor child")
    };
    let ValueType::Option(input_root) = &input else {
        unreachable!()
    };
    assert!(Arc::ptr_eq(child, input_root));
    native
        .collect(&[], &[], &baseline(&[&constructed]), &mut origins)
        .expect("actual mark follows original descriptor children");
    drop(constructed);
    let probe = probe.expect("actual native std Arc probe");
    assert!(probe.upgrade().is_some());
    native
        .collect(&[], &[], &baseline(&[]), &mut origins)
        .expect("original sweep");
    assert!(
        probe.upgrade().is_none(),
        "actual descriptor root released after its baseline disappears"
    );
    assert_eq!(
        Arc::strong_count(input_root),
        1,
        "shared input descriptor's temporary/new pins also released"
    );
}

#[trace("FR-226-AC-13", "FR-226-AC-16")]
#[test]
fn controlled_descriptor_refuses_unknown_child_and_rolls_back_new_parent_pin() {
    let owner = DiagnosticBudget::new(
        100_000_000,
        super::super::source_tests::LIMITS,
        &Cancel::new(),
    );
    let mut native = NativeValues::new(&owner);
    let node = NodeKey::new(
        "descriptor-input",
        vec![PathSegment::Text("leaf".into())],
        0,
    )
    .expect("original native input");
    let mut probe = None;
    let result = native.with_copy_inputs(|budget| {
        budget.construct_type_input(&mut |budget| {
            filament_exact::Reservation::reserve(budget, 256 + 8)?;
            // Deliberate invalid trusted caller: original shared child has NOT
            // been registered before the factory. The real adapter must reject
            // this case, rather than adopting borrowed child backing for free.
            let output = ValueType::option(ValueType::Composite(node.clone()));
            let ValueType::Option(root) = &output else {
                unreachable!()
            };
            probe = Some(Arc::downgrade(root));
            Ok(output)
        })
    });
    assert!(matches!(result, Err(ProjectionStop::Fault(_))));
    assert!(
        probe
            .expect("actual native output allocated before validation")
            .upgrade()
            .is_none(),
        "failed output pin is atomically rolled back"
    );
    assert!(
        matches!(
            native.retained.require_origin_node(&node),
            Err(ProjectionStop::Fault(_))
        ),
        "borrowed node never acquired free input status"
    );
}

#[trace("FR-226-AC-13", "FR-226-AC-16")]
#[test]
fn controlled_descriptor_zero_grant_preserves_first_stop_before_factory() {
    let owner = DiagnosticBudget::new(0, super::super::source_tests::LIMITS, &Cancel::new());
    let mut native = NativeValues::new(&owner);
    let mut reached = false;
    let result = native.with_copy_inputs(|budget| {
        let result = budget.construct_type_input(&mut |budget| {
            filament_exact::Reservation::reserve(budget, 256 + 8)?;
            reached = true;
            Ok(ValueType::option(ValueType::Boolean))
        });
        owner.cancel(filament_exact::CancelCause::Requested);
        result
    });
    assert!(matches!(
        result,
        Err(ProjectionStop::Owned(BudgetStop::Limit(_)))
    ));
    assert!(!reached);
    assert_eq!(owner.usage().retained_bytes, 0);
}
